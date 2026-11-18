{
  description = "gofers-keep: pinned development environment";

  # Everything that has to match is pinned here and in flake.lock:
  #   * Aeneas, and through it Charon and the Rust nightly Charon is built
  #     against;
  #   * the Lean toolchain Aeneas's Lean library is built against.
  # Lean libraries (Aeneas's own, Mathlib) are fetched by Lake and pinned by
  # commit in lean/lake-manifest.json.
  inputs = {
    aeneas.url = "github:AeneasVerif/aeneas/1dc8ad31b1b062a77c50e29144a6c7bba955fa09";
    # One nixpkgs for everything: the one Aeneas is tested with.
    nixpkgs.follows = "aeneas/nixpkgs";
  };

  outputs = { self, nixpkgs, aeneas }:
    let
      # The official Lean releases, checked against these hashes. Lean's own
      # flake only serves people who build Lean itself, so the release
      # binaries are used as they are.
      #
      # The default version must be the one in
      # aeneas/backends/lean/lean-toolchain and in lean/lean-toolchain.
      leanVersion = "4.36.0-rc2";
      # The version the Arm64 verification engine is written for
      # (sfi-arm64/lean-toolchain). Its shell is `nix develop .#engine`.
      engineLeanVersion = "4.34.0";
      # Get a hash with `nix store prefetch-file <url>`.
      # To add Linux: add the file and hash, and patch the binaries'
      # interpreter paths (autoPatchelfHook).
      leanRelease = {
        "4.36.0-rc2".aarch64-darwin = {
          file = "lean-4.36.0-rc2-darwin_aarch64.tar.zst";
          hash = "sha256-gAwJrbgaxmf9no5CEdVL3FzF4ZOxB1mfaucvae6bka0=";
        };
        "4.34.0".aarch64-darwin = {
          file = "lean-4.34.0-darwin_aarch64.tar.zst";
          hash = "sha256-afJj+m4hu8JGa7+xr/zZJHnuJxTIg6B95UjgmaWSKTI=";
        };
      };
      systems = builtins.attrNames leanRelease.${leanVersion};
      forAllSystems = f: nixpkgs.lib.genAttrs systems f;
      leanFor = version: pkgs: pkgs.stdenv.mkDerivation {
        pname = "lean4-bin";
        inherit version;
        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v${version}/${leanRelease.${version}.${pkgs.stdenv.hostPlatform.system}.file}";
          inherit (leanRelease.${version}.${pkgs.stdenv.hostPlatform.system}) hash;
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
    in
    {
      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          # The Rust toolchain Charon reads the code with, used for building
          # and testing too, so that there is one Rust.
          rust = aeneas.inputs.charon.packages.${system}.rustToolchain;
        in
        {
          default = pkgs.mkShell {
            packages = [
              (leanFor leanVersion pkgs)
              aeneas.packages.${system}.aeneas
              rust
              pkgs.python3
              pkgs.git
            ];
          };
          # For sfi-arm64/, which builds against the Arm64 verification
          # engine. Lean only: nothing here goes through Aeneas. Python is
          # for tools/sfi_arm64_mutants.py.
          engine = pkgs.mkShell {
            packages = [
              (leanFor engineLeanVersion pkgs)
              pkgs.python3
              pkgs.git
            ];
          };
        });
    };
}
