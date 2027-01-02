{
  inputs = {
    gen-harness.url = "github:sini/gen-harness";

    # nixpkgs is the CI runner's dependency (the nix-unit harness, treefmt) and supplies the `lib`
    # the test modules use. It enters ONLY in ci/, never as a `lib/` dep: the library is
    # nixpkgs-lib-free, which `ci/tests/purity.nix` enforces.
    nixpkgs.url = "https://channels.nixos.org/nixos-unstable/nixexprs.tar.xz";

    # ★ THE SUBSTRATE IS TAKEN DIRECTLY, NEVER THROUGH THE HUB. The hub pins this repository, so a
    # hub input here closes a cycle in the oracle graph (ADR-0037: there are no cycles; the hub is no
    # gen library's input except gen-demo and demos/examples). The four members the root flake
    # declares, with its `follows`; `gen-program` serves the library's program route and the fixture.
    # The entry-path agreement cell that once needed the hub is the hub's own property and lives in
    # its ci as `hub-entry-agreement`.
    gen-prelude.url = "github:sini/gen-prelude";
    gen-graph.url = "github:sini/gen-graph";
    gen-graph.inputs.gen-prelude.follows = "gen-prelude";
    gen-select.url = "github:sini/gen-select";
    gen-scope.url = "github:sini/gen-scope";
    gen-scope.inputs.gen-prelude.follows = "gen-prelude";
    gen-scope.inputs.gen-graph.follows = "gen-graph";
    gen-program.url = "github:sini/gen-program";
    gen-program.inputs.gen-prelude.follows = "gen-prelude";
    gen-program.inputs.gen-scope.follows = "gen-scope";
    gen-program.inputs.gen-identity.follows = "gen-scope/gen-identity";
  };

  outputs =
    inputs@{
      gen-harness,
      ...
    }:
    let
      prelude = inputs.gen-prelude.lib;
      graph = inputs.gen-graph.lib;
      select = inputs.gen-select.lib;
      scope = inputs.gen-scope.lib;
      # The application the hub's `lib/hubSubstrate.nix` performs for `program`, and the ONE
      # gen-program instance this oracle holds: the library's program route and the fleet fixture
      # both take it.
      genProgram = inputs.gen-program.lib {
        inherit prelude scope;
        algebra = inputs.gen-program.inputs.gen-algebra.lib;
        identity = inputs.gen-scope.inputs.gen-identity.lib;
      };
      genInspect = import ../lib {
        inherit
          prelude
          graph
          select
          scope
          ;
        program = genProgram;
      };

      mkFleet =
        genInspect': silenced:
        import ../examples/fleet {
          genInspect = genInspect';
          inherit genProgram silenced;
        };

      # `examples/fleet/flake.nix` takes the hub for its substrate. Its `outputs` are applied here to
      # a stand-in `gen.lib.roster` built from this oracle's own inputs, so the example's flake is
      # evaluated against the working tree with no hub input and no cycle.
      fleetFlake = (import ../examples/fleet/flake.nix).outputs {
        inherit (inputs) nixpkgs;
        gen.lib.roster = {
          inherit
            prelude
            graph
            select
            scope
            ;
          program = genProgram;
        };
      };
    in
    gen-harness.lib.mkCi {
      inherit inputs;
      name = "gen-inspect";
      testModules = ./tests;
      specialArgs = {
        inherit
          genInspect
          genProgram
          mkFleet
          fleetFlake
          ;
        genScope = scope;
        # The nodes the calculus reaches from `from` over the IR's lifted scope under the path
        # expression `term`, sorted. The alphabet is the IR's own label vocabulary and the
        # data filter admits every node, so the answer is reachability and nothing finer.
        reachFrom =
          ir: term: from:
          prelude.sort builtins.lessThan (
            map (a: a.node)
              (scope.resolve {
                wf = scope.wellFormed {
                  alphabet = ir.labels;
                  expression = term;
                };
                dataFilter = _: true;
              } ir.graph from).answers
          );
        genSelect = select;
        genPrelude = prelude;
        # The two arms of the example fleet, built once and shared. `admitted` is the whole subject;
        # `withdrawn` asserts the control atom and loses the rule's conclusion.
        admitted = mkFleet genInspect false;
        withdrawn = mkFleet genInspect true;
      };
      # Cells whose subject is an error MESSAGE cannot live under `testModules`: the batch asserter
      # behind `checks.default` quantifies over `flake.tests` and forces every `expr`
      # UNCONDITIONALLY, so a cell with a throwing `expr` CRASHES that gate instead of failing it.
      # They get their own output, read by `nix-unit --flake ./ci#testsError`, and being outside
      # ./tests is what keeps that split structural rather than conventional.
      extraModules = [
        ./tests-error.nix
        # The per-process cells: a cost is a count over one evaluator process, read by
        # `ci --tests-process`, never a check.
        ./tests-process.nix
      ];
    };
}
