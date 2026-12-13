# WHY-NOT: THE WITHDRAWN TABLE AND `i.whyNot`, THE DUAL OF `why`.
#
# A withdrawn edge is a labelled declaration's edge whose every head the model resolves false:
# gen-program's `declined`, ADR-0019's FALSE set. `i.whyNot` answers it, and a `reaches` atom that
# does not hold, with every rule of the atom and each rule's unusable literals (VGRS 1991 Def 3.1).
# The refusals (an atom that holds, a mistyped dst, `withdrawn` in `i.query`, a register kind named
# for one of the IR's own tables) are asserted by message in `ci/tests-error.nix`; the cells here are
# their live controls.
{
  genInspect,
  genProgram,
  genScope,
  genSelect,
  admitted,
  withdrawn,
  ...
}:
let
  A = admitted.inspector;
  W = withdrawn.inspector;
  rk = builtins.toJSON [
    "rings"
    "hemony"
    "bourdon"
  ];
  reaches =
    s: d:
    builtins.toJSON [
      "reaches"
      "*"
      s
      d
    ];
  hemonyRow = {
    src = "hemony";
    dst = "bourdon";
    label = "rings";
  };
  silencedTuple = {
    atom = "silenced:hemony:bourdon";
    sign = "neg";
    verdict = "true";
  };

  # ── THE PROMOTING SUBJECT (the gate's C1 arm) ──
  # `ci/tests-error.nix`'s `promotingDeclarations true` with its real mint: one labelled edge and one
  # promoted head under one guard, both included. `ruleEdges`' `candidates` carries the promotion's two
  # incident edges and `reached` does not, so a withdrawn set built as `candidates − reached` lists
  # both seam edges here, while the FALSE set is empty.
  promotingDeclarations = [
    {
      head = "go";
      relata = [ ];
    }
    {
      head = "reach:a:b";
      pos = [ "go" ];
      relata = [
        "a"
        "b"
      ];
      label = "reach";
    }
    {
      head = "seam:a:b";
      pos = [ "go" ];
      relata = {
        left = "a";
        right = "b";
      };
      promote = "seam";
    }
  ];
  promotingModel = genProgram.model {
    program = genProgram.program [
      "a"
      "b"
    ] promotingDeclarations;
    interpretation = [ ];
    prior = null;
    complete = true;
  };
  promotingMinted =
    let
      p = genProgram.ruleEdges promotingModel promotingDeclarations;
      entity = i: {
        pass = 0;
        identifier = i;
        kind = "v";
        relata = { };
        content = { };
        site = "t:${i}";
      };
      all = genScope.mintStrata { } (
        [
          (entity "a")
          (entity "b")
        ]
        ++ map (r: r // { pass = 1; }) p.promoted
      );
    in
    {
      nodes = { inherit (all.nodes) "seam:a:b"; };
      edges = builtins.filter (e: e.from == "seam:a:b") all.edges;
    };
  promotingIr = genInspect.materializeIr {
    register.v = {
      a = { };
      b = { };
    };
    relations = { };
    declarations = promotingDeclarations;
    model = promotingModel;
    minted = promotingMinted;
  };

  # ── IR′ CARRY ──
  keepOnly = ids: W.select (genSelect.anyOf (map (id: genSelect.attrs { name = id; }) ids));
in
{
  flake.tests.whyNot = {
    # ── W1: THE WITHDRAWN VIEW ──
    test-w1-the-withdrawn-arm-withdraws-the-silenced-edge = {
      expr = {
        keys = builtins.attrNames W.facts.withdrawn;
        rows = W.show "SELECT src, dst, label FROM withdrawn";
        edges = builtins.length W.facts.edges;
      };
      expected = {
        keys = [ rk ];
        rows = [ hemonyRow ];
        edges = 13;
      };
    };
    test-w1-control-the-admitted-arm-withdraws-nothing = {
      expr = {
        keys = builtins.attrNames A.facts.withdrawn;
        rows = A.show "SELECT src, dst, label FROM withdrawn";
        edges = builtins.length A.facts.edges;
      };
      expected = {
        keys = [ ];
        rows = [ ];
        edges = 14;
      };
    };
    # C1: an included promotion's incident edges are not withdrawn. The control is the same IR's
    # promoted node and its two edges, present.
    test-w1-an-included-promotion-withdraws-no-edge = {
      expr = {
        withdrawn = promotingIr.withdrawn;
        table = promotingIr.tables.withdrawn;
        seamEdges = map (e: "${e.label}:${e.src}:${e.dst}") (
          builtins.filter (e: e.src == "seam:a:b") promotingIr.edges
        );
      };
      expected = {
        withdrawn = { };
        table = { };
        seamEdges = [
          "left:seam:a:b:a"
          "right:seam:a:b:b"
        ];
      };
    };
    # A withdrawn edge is not an edge: no `origins` key and no `edge` row.
    test-w1-a-withdrawn-edge-is-in-no-edge-field = {
      expr = {
        origin = W.facts.origins ? ${rk};
        edgeRow = W.facts.tables.edge ? ${rk};
        edge = builtins.any (e: e.src == "hemony" && e.dst == "bourdon") W.facts.edges;
      };
      expected = {
        origin = false;
        edgeRow = false;
        edge = false;
      };
    };

    # ── W2: whyNot NAMES THE BLOCKER ──
    test-w2-whynot-names-the-negative-literal-that-blocks-the-rule = {
      expr = W.whyNot rk;
      expected = {
        kind = "rule";
        rules = [
          {
            rule = {
              head = "rings:hemony:bourdon";
              pos = [
                "enrolled:hemony:full-circle"
                "admits:bourdon:full-circle"
              ];
              neg = [ "silenced:hemony:bourdon" ];
            };
            body = [
              {
                atom = "enrolled:hemony:full-circle";
                sign = "pos";
                verdict = "true";
              }
              {
                atom = "admits:bourdon:full-circle";
                sign = "pos";
                verdict = "true";
              }
              silencedTuple
            ];
            unusable = [ silencedTuple ];
          }
        ];
      };
    };
    # Completeness over the subject's declarations: every rule of every withdrawn key has a body
    # literal false in the model.
    test-w2-every-refutation-has-an-unusable-literal = {
      expr = builtins.all (k: builtins.all (r: r.unusable != [ ]) W.facts.withdrawn.${k}.rules) (
        builtins.attrNames W.facts.withdrawn
      );
      expected = true;
    };

    # ── W3: whyNot OVER reaches ──
    # Each rule of `reaches(*,campanile,bourdon)` is one IR edge into bourdon; its unusable literal is
    # the positive `reaches(*,campanile,<src>)`, false. Two edges in the admitted arm, one in the
    # withdrawn arm (the rings edge is gone).
    test-w3-whynot-over-reaches-lists-every-rule-of-the-atom = {
      expr =
        map
          (
            i:
            let
              a = i.whyNot (reaches "campanile" "bourdon");
            in
            {
              inherit (a) kind;
              unusable = map (r: r.unusable) a.rules;
            }
          )
          [
            A
            W
          ];
      expected =
        let
          blocked = s: [
            {
              atom = reaches "campanile" s;
              sign = "pos";
              verdict = "false";
            }
          ];
        in
        [
          {
            kind = "query";
            unusable = [
              (blocked "evensong")
              (blocked "hemony")
            ];
          }
          {
            kind = "query";
            unusable = [ (blocked "evensong") ];
          }
        ];
    };

    # ── W4: NO RULE, AND ITS TYPO PAIR (the typo is the error-plane cell) ──
    # No IR edge enters hemony, so no rule derives `reaches(*,campanile,hemony)`: zero rules,
    # vacuously complete.
    test-w4-an-atom-no-rule-derives-answers-zero-rules = {
      expr = A.whyNot (reaches "campanile" "hemony");
      expected = {
        kind = "query";
        rules = [ ];
      };
    };

    # ── W5 controls: the same entries answer `why` where the atom holds ──
    test-w5-control-why-answers-the-held-atoms = {
      expr = {
        edge = (A.why rk).kind;
        reaches = (A.why (reaches "hemony" "bourdon")).kind;
      };
      expected = {
        edge = "rule";
        reaches = "query";
      };
    };

    # ── W6 control: `show` answers the text `query` refuses ──
    test-w6-control-show-answers-withdrawn-from-and-join = {
      expr = {
        from = W.show "SELECT src FROM withdrawn";
        join = W.show "SELECT w.dst FROM edge e JOIN withdrawn w ON e.src = w.src WHERE e.dst = 'chiming'";
      };
      expected = {
        from = [ { src = "hemony"; } ];
        join = [ { dst = "bourdon"; } ];
      };
    };

    # ── C3 control: a kind that is not one of the IR's own table names keeps its own table ──
    test-c3-control-a-near-miss-kind-keeps-its-table = {
      expr =
        builtins.attrNames
          (genInspect.materializeIr {
            register.edges.a = { };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          }).tables;
      expected = [
        "edge"
        "edges"
        "withdrawn"
      ];
    };

    # ── W7: THE IR′ CARRY ──
    test-w7-select-keeps-a-withdrawn-row-iff-both-endpoints-survive = {
      expr =
        map
          (ir: {
            field = builtins.attrNames ir.withdrawn;
            table = builtins.attrNames ir.tables.withdrawn;
          })
          [
            (keepOnly [
              "hemony"
              "bourdon"
            ])
            (keepOnly [ "hemony" ])
          ];
      expected = [
        {
          field = [ rk ];
          table = [ rk ];
        }
        {
          field = [ ];
          table = [ ];
        }
      ];
    };
    test-w7-kept-holds-no-withdrawn-key = {
      expr =
        let
          k = W.kept (W.query "SELECT src, dst FROM edge WHERE label = 'enrolled'");
        in
        {
          field = k.withdrawn;
          table = k.tables.withdrawn;
          edges = k.edges != [ ];
        };
      expected = {
        field = { };
        table = { };
        edges = true;
      };
    };
  };
}
