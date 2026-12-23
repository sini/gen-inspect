# CELL 1 — THE IR, AND IT ASSERTS THE DOOR AS WELL AS THE FIGURES.
#
# ★★ THE LOAD-BEARING ASSERTION IS `reached ⊆ attrNames origins`. Every edge gen-program's
# `ruleEdges` reaches is an IR key, or `materializeIr` refuses BY NAME. It is CONTAINMENT and not
# equality because the IR also holds declared edges the program never mentions. The `silenced`
# control atom carries no label, so it names no edge.
#
# ★★ AN UNDEFINED HEAD IS REFUSED, NOT DROPPED. The refusal is `ci/tests-error.nix`'s; its CONTROL is
# here: the same fixture with the contest removed resolves the head `true`, and the edge is in the IR.
#
# ★ FORCE THE WHOLE IR, DO NOT COUNT IT. `builtins.length` forces the list SPINE and not one origin,
# so a stray-atom build reads its full edge count at exit 0 under a count assertion; `deepSeq` is
# what makes it exit 1. Every cell below that names a figure therefore reads it off a `deepSeq`-ed
# IR rather than off an unforced one — `test-the-whole-ir-forces` is the cell that does the forcing
# and the rest read figures from the value it forced.
{
  admitted,
  withdrawn,
  genInspect,
  genProgram,
  ...
}:
let
  ir = admitted.inspector.facts;
  irOut = withdrawn.inspector.facts;

  # The serializable projection: the IR carries a gen-graph value, and a graph holds ACCESSORS, so a
  # deep force of the whole IR is a force of everything except what `deepSeq` cannot enter anyway.
  forced =
    x:
    builtins.deepSeq {
      inherit (x)
        nodes
        edges
        tables
        kinds
        labels
        origins
        ;
    } true;

  originKind =
    k: x:
    builtins.length (
      builtins.filter (
        e:
        if k == "declaration" then
          e.origin.declarations != [ ]
        else
          (e.origin.derivations != [ ] || e.origin.promotions != [ ])
      ) x.edges
    );
  key =
    label: src: dst:
    builtins.toJSON [
      label
      src
      dst
    ];
  keysOf =
    x:
    map (e: key e.label e.src e.dst) (
      builtins.filter (e: (e.origin.derivations != [ ] || e.origin.promotions != [ ])) x.edges
    );

  # The negative-cycle fixture of `ci/tests-error.nix` WITHOUT its contest: `reach:a:b :- not held:a:b`
  # and no rule for `held:a:b`, so the head is `true` rather than UNDEFINED.
  uncontested =
    let
      declarations = [
        {
          head = "reach:a:b";
          neg = [ "held:a:b" ];
          relata = [
            "a"
            "b"
          ];
          label = "reach";
        }
      ];
      model = genProgram.model {
        program = genProgram.program [
          "a"
          "b"
        ] declarations;
        interpretation = [ ];
        prior = null;
        complete = true;
      };
    in
    {
      inherit model;
      ir = genInspect.materializeIr {
        register.v = {
          a = { };
          b = { };
        };
        relations = { };
        inherit declarations model;
        minted = {
          nodes = { };
          edges = [ ];
        };
      };
    };
  reachedOf =
    declarations: model:
    map (e: key e.label e.from e.to) (genProgram.ruleEdges model declarations).reached;
in
{
  flake.tests.ir = {
    # THE FORCE. This is the cell the ★ above is about: it is not a figure, it is the reach.
    test-the-whole-ir-forces = {
      expr = forced ir;
      expected = true;
    };
    test-the-withdrawn-ir-forces = {
      expr = forced irOut;
      expected = true;
    };

    test-nodes-and-kinds = {
      expr = {
        nodes = builtins.length ir.nodes;
        kinds = builtins.attrNames ir.kinds;
      };
      expected = {
        nodes = 14;
        kinds = [
          "belfry"
          "chime"
          "peal"
          "ringer"
          "tocsin"
        ];
      };
    };

    test-edges-split-by-origin = {
      expr = {
        total = builtins.length ir.edges;
        declaration = originKind "declaration" ir;
        rule = originKind "rule" ir;
        origins = builtins.length (builtins.attrNames ir.origins);
      };
      expected = {
        total = 14;
        declaration = 12;
        rule = 2;
        origins = 14;
      };
    };

    # ★★ `enrolled` IS BOTH A DECLARED AND A DERIVED LABEL, AND THAT IS THE POINT. `hemony` is
    # declared enrolled in `chiming` and DERIVED enrolled in `full-circle`; the IR carries both under
    # one label, each with its own origin. A construction filtering rule edges through a
    # hand-written label list drops the derived one WITH NO DIAGNOSTIC — the defect this cell's red
    # arm reproduces, and `ci/tests-error.nix` holds the refusal that now catches it.
    test-the-rule-keys-include-a-derived-edge-at-a-declared-label = {
      expr = keysOf ir;
      expected = [
        (key "enrolled" "hemony" "full-circle")
        (key "rings" "hemony" "bourdon")
      ];
    };

    test-every-edge-carries-its-evidence = {
      expr = builtins.all (
        e:
        builtins.attrNames e.origin == [
          "declarations"
          "derivations"
          "facts"
          "promotions"
        ]
      ) ir.edges;
      expected = true;
    };

    # THE CONTAINMENT, ASSERTED RATHER THAN INFERRED FROM THE COUNTS. The counts above would agree
    # with a build whose origins keyed twelve declared edges and two arbitrary strings.
    test-every-reached-edge-is-an-ir-key = {
      expr = builtins.filter (k: !(ir.origins ? ${k})) (reachedOf admitted.declarations admitted.model);
      expected = [ ];
    };

    # The containment above quantifies over something: the fleet reaches five edges, three facts and
    # two rule edges.
    test-the-fleet-reaches-edges = {
      expr = builtins.length (reachedOf admitted.declarations admitted.model);
      expected = 5;
    };

    # ── THE CONTROL FOR THE UNDEFINED-HEAD REFUSAL ──
    test-an-uncontested-head-is-true-and-its-edge-is-a-rule-edge = {
      expr = {
        verdict = uncontested.model.verdict "reach:a:b";
        edges = map (
          e: "${e.label}:${e.src}:${e.dst}:${if e.origin.derivations != [ ] then "rule" else "missing"}"
        ) uncontested.ir.edges;
        forced = forced uncontested.ir;
      };
      expected = {
        verdict = "true";
        edges = [ "reach:a:b:rule" ];
        forced = true;
      };
    };

    test-labels-and-tables = {
      expr = {
        inherit (ir) labels;
        tables = builtins.attrNames ir.tables;
        tocsinColumns = builtins.attrNames ir.tables.tocsin.bourdon;
      };
      expected = {
        labels = [
          "absorbs"
          "admits"
          "enrolled"
          "housed"
          "hung"
          "rings"
        ];
        tables = [
          "adjudication"
          "belfry"
          "chime"
          "edge"
          "peal"
          "ringer"
          "tocsin"
          "withdrawn"
        ];
        tocsinColumns = [
          "belfry"
          "kind"
          "name"
          "weight"
        ];
      };
    };

    # ── THE SECOND ARM. The rule's conclusion withdrawn, and the fixture is otherwise identical. ──
    test-withdrawing-the-rule-drops-exactly-one-edge = {
      expr = {
        total = builtins.length irOut.edges;
        declaration = originKind "declaration" irOut;
        rule = originKind "rule" irOut;
        origins = builtins.length (builtins.attrNames irOut.origins);
        keys = keysOf irOut;
        ringsPresent = irOut.origins ? ${key "rings" "hemony" "bourdon"};
        nodesUnchanged = builtins.length irOut.nodes;
        labelsUnchanged = irOut.labels;
      };
      expected = {
        total = 13;
        declaration = 12;
        rule = 1;
        origins = 13;
        keys = [ (key "enrolled" "hemony" "full-circle") ];
        ringsPresent = false;
        nodesUnchanged = 14;
        labelsUnchanged = [
          "absorbs"
          "admits"
          "enrolled"
          "housed"
          "hung"
          "rings"
        ];
      };
    };
  };
}
