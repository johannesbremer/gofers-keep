{
  description = "gofers-keep: pinned development environment";

  # One environment for the whole repository. Everything that has to match
  # is pinned here and in flake.lock:
  #   * Aeneas, and through it Charon and the Rust nightly Charon is built
  #     against;
  #   * one Lean toolchain, the one Aeneas's Lean library is built against;
  #   * the toolchain for guest programs: clang and lld, and musl and the
  #     compiler's runtime library for arm64 Linux;
  #   * gVisor's source, at one commit of its `go` branch, and the Go
  #     modules it needs;
  #   * three images from Docker's registry, by digest, to start
  #     containers from in tests, and ten more that many people run, which
  #     are fetched only when they are asked for.
  # Lean libraries (Aeneas's own, Mathlib, the Arm64 verification engine)
  # are fetched by Lake and pinned by commit in the lake-manifest.json files.
  inputs = {
    aeneas.url = "github:AeneasVerif/aeneas/1dc8ad31b1b062a77c50e29144a6c7bba955fa09";
    # One nixpkgs for everything: the one Aeneas is tested with.
    nixpkgs.follows = "aeneas/nixpkgs";
    # gVisor, as source only: its `go` branch, which builds with plain Go.
    # It is patched and built by gvisor/build.sh, and what is built runs
    # only inside the sandbox.
    gvisor = {
      url = "github:google/gvisor/6010e08ece1a55dc770fedd73bbbc3ead61e1cbe";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, aeneas, gvisor }:
    let
      # The official Lean releases, checked against these hashes. Lean's own
      # flake only serves people who build Lean itself, so the release
      # binaries are used as they are.
      #
      # The version must be the one in aeneas/backends/lean/lean-toolchain
      # and in every lean-toolchain file of this repository.
      leanVersion = "4.36.0-rc2";
      # Get a hash with `nix store prefetch-file <url>`.
      # To have Lean on Linux too: add the file and hash, and patch the
      # binaries' interpreter paths (autoPatchelfHook).
      leanRelease = {
        aarch64-darwin = {
          file = "lean-${leanVersion}-darwin_aarch64.tar.zst";
          hash = "sha256-gAwJrbgaxmf9no5CEdVL3FzF4ZOxB1mfaucvae6bka0=";
        };
      };
      # The systems `keep` runs on. On arm64 Linux the environment is for
      # building and testing `keep` only: it has no Lean and no Aeneas, and
      # the proofs are checked on a Mac.
      systems = [ "aarch64-darwin" "aarch64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems f;
      leanFor = pkgs: pkgs.stdenv.mkDerivation {
        pname = "lean4-bin";
        version = leanVersion;
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${leanVersion}/${leanRelease.${pkgs.stdenv.hostPlatform.system}.file}";
          inherit (leanRelease.${pkgs.stdenv.hostPlatform.system}) hash;
        };
        nativeBuildInputs = [ pkgs.zstd ];
        # The binaries are signed and self-contained. Rewriting them breaks
        # the signature.
        dontConfigure = true;
        dontBuild = true;
        dontStrip = true;
        dontFixup = true;
        installPhase = "mkdir -p $out && cp -R . $out/";
      };
      # Images for arm64 Linux as the registry has them, each by its
      # digest: files of the format `docker save` writes. Get digest and
      # hash with `nix run nixpkgs#nix-prefetch-docker -- --image-name
      # NAME --image-tag TAG --arch arm64 --os linux`.
      imageFor = pkgs: { name, tag, digest, hash }: pkgs.dockerTools.pullImage {
        imageName = name;
        imageDigest = digest;
        inherit hash;
        finalImageName = name;
        finalImageTag = tag;
        os = "linux";
        arch = "arm64";
      };
      # Images that many people run, to try containers on
      # (`tools/images.py`), each by its digest. They are not part of the
      # environment: one is fetched when it is asked for, with `nix build
      # .#image-NAME`. One that has no hash for Nix yet is only fetched
      # without Nix (`tools/fetch_image.py`).
      popular = nixpkgs.lib.filterAttrs (_: pin: pin ? hash)
        (builtins.fromJSON (builtins.readFile ./tools/images.json));
    in
    {
      packages = forAllSystems (system:
        let pkgs = import nixpkgs { inherit system; };
        in nixpkgs.lib.mapAttrs' (name: spec: {
          name = "image-${name}";
          value = imageFor pkgs spec;
        }) popular);
      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          # Packages for the guest's system, arm64 Linux. They are not
          # built here: Nix fetches them from the binary cache. Only
          # libraries are taken from them, nothing that would have to run.
          # On arm64 Linux they are the host's own packages.
          guestPkgs = import nixpkgs { system = "aarch64-linux"; };
          # The Rust toolchain Charon reads the code with, used for building
          # and testing too, so that there is one Rust.
          rust = aeneas.inputs.charon.packages.${system}.rustToolchain;
          # The Go modules gVisor needs, as a `vendor` directory. Fetched
          # once, by hash; building gVisor then needs no network. Only
          # `go mod vendor` runs here, nothing of gVisor's own.
          gvisorVendor = (pkgs.buildGo127Module {
            pname = "gvisor-modules";
            version = "20261116";
            src = gvisor;
            vendorHash = "sha256-Hk9wHVoaRmYXsKZNa7hy+Alstf6iUCP8zccZO4MKfjc=";
          }).goModules;
          image = imageFor pkgs;
        in
        {
          default = pkgs.mkShell {
            packages = nixpkgs.lib.optionals (leanRelease ? ${system}) [
              (leanFor pkgs)
              aeneas.packages.${system}.aeneas
            ] ++ [
              rust
              pkgs.python3
              pkgs.git
            ];
            # For building guest programs (arm64 Linux) in guest/. Given by
            # path and not put on PATH, where they would shadow the host's
            # compiler.
            GUEST_CC = "${pkgs.llvmPackages.clang-unwrapped}/bin/clang";
            GUEST_LD = "${pkgs.llvmPackages.lld}/bin/ld.lld";
            GUEST_OBJDUMP = "${pkgs.llvmPackages.llvm}/bin/llvm-objdump";
            # A C library for guest programs: musl, with its headers, and
            # the compiler's runtime library for arm64.
            GUEST_MUSL = "${guestPkgs.musl}";
            GUEST_MUSL_DEV = "${guestPkgs.musl.dev}";
            GUEST_RT = "${guestPkgs.llvmPackages.compiler-rt}/lib/linux/libclang_rt.builtins-aarch64.a";
            # Go, for guest programs with the Go runtime. It builds for
            # arm64 Linux by itself. The version gVisor's source asks for.
            GUEST_GO = "${pkgs.go_1_27}/bin/go";
            # The certificates of who is trusted to say whose a server
            # is, for the program that fetches images (pull/build.sh): it
            # runs in a container, which has none of its own.
            KEEP_CA_BUNDLE = "${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt";
            # gVisor's source and its Go modules, for gvisor/build.sh.
            GVISOR_SRC = "${gvisor}";
            GVISOR_VENDOR = "${gvisorVendor}";
            GVISOR_PATCH = "${pkgs.gnupatch}/bin/patch";
            # Images to start containers from in tests.
            IMAGE_HELLO_WORLD = image {
              name = "hello-world";
              tag = "latest";
              digest = "sha256:1e4c05b897a751332ce85c7e9449da2d93514ea2dea6dbb0e2753c9e949b2bfa";
              hash = "sha256-i25dlyFdx9dy2zvkTFifPnbdmeiLdLM8k3rerVVpFkc=";
            };
            IMAGE_ALPINE = image {
              name = "alpine";
              tag = "3.22";
              digest = "sha256:49340b346798875b5592e5d420241f2f9cfba5f47e62ebb1446a1b34734e898f";
              hash = "sha256-pULQVHKdfaIivD/OS2goeo8BZaSBIYWNLdDYOVGC6D8=";
            };
            IMAGE_BUSYBOX = image {
              name = "busybox";
              tag = "1.37";
              digest = "sha256:a7dbc319b1438115a207e11930dc4bb3e643dcb3ec0bdd694bb36cd8fad289ec";
              hash = "sha256-xtAl7oef8XJ547e4zFX32YvF8dR24+rwWzlCyN99O/I=";
            };
          };
        });
    };
}
