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
      # To add Linux: add the file and hash, and patch the binaries'
      # interpreter paths (autoPatchelfHook).
      leanRelease = {
        aarch64-darwin = {
          file = "lean-${leanVersion}-darwin_aarch64.tar.zst";
          hash = "sha256-gAwJrbgaxmf9no5CEdVL3FzF4ZOxB1mfaucvae6bka0=";
        };
      };
      systems = builtins.attrNames leanRelease;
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
      # (`tools/images.py`). Docker's own official images, each by its
      # digest. They are not part of the environment: one is fetched when
      # it is asked for, with `nix build .#image-NAME`.
      popular = {
        ubuntu = {
          name = "ubuntu";
          tag = "24.04";
          digest = "sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b";
          hash = "sha256-V88+kxgi5eAjRsEEWb45AMEvb5z8x8tPQStuBsknmYI=";
        };
        debian = {
          name = "debian";
          tag = "bookworm-slim";
          digest = "sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e";
          hash = "sha256-/OSU9odfwIh2SWIYPwJVnNKDKgVXV4bz/XVWxEA5Om4=";
        };
        nginx = {
          name = "nginx";
          tag = "stable";
          digest = "sha256:755983e0e0e568e4c86297cc91485d7a6f9fb73e42d8a19cdba3eac9e8b8cfc9";
          hash = "sha256-IPpho3SdsseoW8NG7s2q3SaaqQGAApHpfSi0SKsDeKc=";
        };
        httpd = {
          name = "httpd";
          tag = "2.4";
          digest = "sha256:eef26a140e2817b6d9fa9b9eba883eb79b5a40032ca988503c8f7e40f90d0959";
          hash = "sha256-G2Uemty3EURkV9OzjiWmDfmvoLi6by0FoIV+ca0Dcds=";
        };
        redis = {
          name = "redis";
          tag = "7";
          digest = "sha256:6b645a37f49b0546582468706b32e71a8b7fbb5ba4583d0f9e27a8004716b738";
          hash = "sha256-51pABa2QCowNbomGQYxquHwirpq+en+82/+k28nkOss=";
        };
        memcached = {
          name = "memcached";
          tag = "1.6";
          digest = "sha256:6b0fd5e4e0d5cce66bb9262363324e35fa3873866aa6f6f8f31acb4a10934923";
          hash = "sha256-fZvzkR0HXCgxnaXUHHbgRanbHN6TxfQUbTBALsX9HaE=";
        };
        postgres = {
          name = "postgres";
          tag = "16";
          digest = "sha256:ce81150802644ddfac1db4da9e63be6f2a3818aa6ee98a7a28838aeea65dc37a";
          hash = "sha256-w8EMQqfA5i0xOeTuXMe7ZXvMDsEwlVb6mnUa32m42KM=";
        };
        mariadb = {
          name = "mariadb";
          tag = "11";
          digest = "sha256:e1d5495f445654134f226f55a41ce0da227116f6f27f283101f405c794d841fc";
          hash = "sha256-Q9Cm9ZNaHpUZCJVBgWVVZBTt1ymOpE3w6VC30LOksmw=";
        };
        python = {
          name = "python";
          tag = "3.12-slim";
          digest = "sha256:191083cdf6c7bda8c76158983163ead5d5cf7b77cf3033e805bb0f5296f51b4b";
          hash = "sha256-8EDf6i6vS5mRa6m/IwQ9bEMU3E57NKwMwMhsxXlsPQo=";
        };
        node = {
          name = "node";
          tag = "22-slim";
          digest = "sha256:be979e5523c76fa4d5ca4ebd3099078f220aa47ec39c48ad5b5df9314debd6eb";
          hash = "sha256-b7zU1nc3ct8sVx9bk5eVbzTfgt/cZ/I91ak2rFqVOng=";
        };
        perl = {
          name = "perl";
          tag = "5.40-slim";
          digest = "sha256:6de6c5ca04dd4a5abcc444eca75a7ad2ecfdf751b0fbb0e15282db85f41cfddc";
          hash = "sha256-yzXqPQK6TXN7Sw0zGdnSAxbQ9ApMI9xbVP/nqWZIMZQ=";
        };
        ruby = {
          name = "ruby";
          tag = "3.3-slim";
          digest = "sha256:97fde153c07a5106a684cedebb49732fc14872c6b15c56d7c97752ee0a07e2b3";
          hash = "sha256-BvwFW/hhkZg013r2kNmQEGvMMZzhayYzV05mba05LT8=";
        };
        php = {
          name = "php";
          tag = "8.3-cli";
          digest = "sha256:a59cecda6bd7ba9b117d3f1047963fdd6e04f8a87012401831ef3caf44324f9a";
          hash = "sha256-8yGwBS6zcy39TfYNATgakTvY0APhHPDH94O2cfeIKQ0=";
        };
        java = {
          name = "eclipse-temurin";
          tag = "21-jre";
          digest = "sha256:d77e090ae1f6970c047b443c6f0a6c1358b0426d44432bb5a7753408cd43de0d";
          hash = "sha256-PpZSNCBX21LD4T+6A7vsN3Bn3rQyD19ggADBJ93tJMA=";
        };
        golang = {
          name = "golang";
          tag = "1.23-alpine";
          digest = "sha256:383395b794dffa5b53012a212365d40c8e37109a626ca30d6151c8348d380b5f";
          hash = "sha256-qBqmaXcKOgByquz5wNTt2Gl5Oys4OfDaE27/8a0lkCU=";
        };
        caddy = {
          name = "caddy";
          tag = "2";
          digest = "sha256:4851e54a46b206517c574821bb5cc67f170d2156041e9fbc4c9193b45e84a75b";
          hash = "sha256-zQPVFviYh+oqh6FCZ+2Frl3cdDApn5hhTtQ408HU4nA=";
        };
        registry = {
          name = "registry";
          tag = "2";
          digest = "sha256:a3d8aaa63ed8681a604f1dea0aa03f100d5895b6a58ace528858a7b332415373";
          hash = "sha256-n4MV33oOCMHgtDqqc5PiV/HNGY1Wc1aUgW0gvWynzFA=";
        };
        haproxy = {
          name = "haproxy";
          tag = "3.0";
          digest = "sha256:611d93bd5888f044fdceb334a11c5db6f555058f8775b90ef575b5e3a0cc9514";
          hash = "sha256-3zWeDcSFMaO7jt0N9ZDktlo92EC4sZPpmDG/KmiPelI=";
        };
        mosquitto = {
          name = "eclipse-mosquitto";
          tag = "2";
          digest = "sha256:fa12172a051310efe5bcb7a6a11b77bd5faacb82cbacd7742aa758bf024fd8e4";
          hash = "sha256-8MEkGXVlkDW81eObK04MAC+ND+Hx52389UOgn9+2vuI=";
        };
        nats = {
          name = "nats";
          tag = "2";
          digest = "sha256:4b83414183aa5fb87cd164962c47eaffd214e84668dc4fa4f1d4c44a3e765ee8";
          hash = "sha256-KPcH8Hd6sQ9NIuDZvlTYHcC5BWaR+LRFJ/p3jhtZMxE=";
        };
        traefik = {
          name = "traefik";
          tag = "3";
          digest = "sha256:00c9734983e74ae35a1fc18eaee9e9da13f3dde95c4e45b3b8c3b60e0dbd2d17";
          hash = "sha256-QEKwmxBWkorozQTDSGdU7n7Ba1FVTrhsIUIk/qXRkrk=";
        };
        rabbitmq = {
          name = "rabbitmq";
          tag = "3";
          digest = "sha256:87178a0ee3e2f52980ba356d38646ed1056705ff2d5ff281f8965456eaa0c1e3";
          hash = "sha256-MhonEETVXhoXBiN0gY+mrye4YdE4g4T8TLjkYw4mi6E=";
        };
        mongo = {
          name = "mongo";
          tag = "7";
          digest = "sha256:41e8195b2791692695e1dc9bd21cd51d0a3af05fff8ace9304a5c1acf94f1ae1";
          hash = "sha256-/SX1tJs+Vne1fcwYMZSmZohAsX1Rftuw9zwqsGjfAs8=";
        };
        tomcat = {
          name = "tomcat";
          tag = "10-jre21";
          digest = "sha256:465ea45da84a7414252f3b85b1aeda06e3cc09d506a9fc9f79c890dbb9d81acc";
          hash = "sha256-N0rt4gfPgWJIGWl92gUz5CDZSkpddZa8YxDVACgChDs=";
        };
      };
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
            packages = [
              (leanFor pkgs)
              aeneas.packages.${system}.aeneas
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
