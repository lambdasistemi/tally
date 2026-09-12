{
  description = "tally — Lean-governed design study of a subbit-shaped credit channel";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    dev-assets-mkdocs.url = "github:paolino/dev-assets?dir=mkdocs";
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      dev-assets-mkdocs,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };
      in
      {
        devShells.default = pkgs.mkShell {
          inputsFrom = [ dev-assets-mkdocs.devShells.${system}.default ];
          packages = [
            pkgs.lean4
            pkgs.just
            pkgs.python3
            pkgs.nodejs
          ];
        };
      }
    );
}
