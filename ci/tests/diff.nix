# `diff`: WHAT ENTERED, WHAT LEFT, AND WHAT STAYED UNDER ANOTHER RECORDED ORIGIN, between two IRs.
#
# The two arms of the example fleet differ by the one rule edge `rings:hemony:bourdon`. The refusals
# are `../tests-error.nix`'s.
{
  genInspect,
  genProgram,
  admitted,
  withdrawn,
  ...
}:
let
  inherit (genInspect) diff;
  i = admitted.inspector;
  a = i.facts;
  w = withdrawn.inspector.facts;

  rings = {
    label = "rings";
    src = "hemony";
    dst = "bourdon";
  };
  k = builtins.toJSON [
    "rings"
    "hemony"
    "bourdon"
  ];
  nothing = {
    added = {
      edges = [ ];
      nodes = [ ];
    };
    removed = {
      edges = [ ];
      nodes = [ ];
    };
    originChanged.edges = [ ];
  };

  reversed =
    xs: builtins.genList (n: builtins.elemAt xs (builtins.length xs - 1 - n)) (builtins.length xs);
  reordered =
    ir:
    ir
    // {
      edges = reversed ir.edges;
      nodes = reversed ir.nodes;
    };

  # A graph with no rule program: its node kind and every edge differ from the fleet's.
  plain =
    (genInspect.fromGraph { } {
      nodes = [
        "hemony"
        "bourdon"
      ];
      perLabel.rings = id: if id == "hemony" then [ "bourdon" ] else [ ];
    }).facts;
  across = diff {
    before = plain;
    after = a;
  };

  planted = a // {
    origins = a.origins // {
      ${k} = {
        declarations = [ { site = "planted"; } ];
        facts = [ ];
        derivations = [ ];
        promotions = [ ];
      };
    };
  };

  # The fleet's declarations with every rule body written backwards: the same program, another record.
  rebodied = genInspect.materializeIr (
    admitted.subject
    // {
      declarations = map (
        d: if d ? pos then d // { pos = reversed d.pos; } else d
      ) admitted.subject.declarations;
    }
  );

  # One edge-labelled head over the given bodies, as an IR.
  headed =
    declarations:
    let
      model = genProgram.model {
        prior = null;
        program = genProgram.program [
          "a"
          "b"
        ] declarations;
        interpretation = [ ];
        complete = true;
      };
    in
    {
      inherit (model) undefinedAtoms;
      ir = genInspect.materializeIr {
        inherit declarations model;
        register.v = {
          a = { };
          b = { };
        };
        relations = { };
        minted = {
          nodes = { };
          edges = [ ];
        };
      };
    };
  edge = {
    head = "e";
    label = "l";
    relata = [
      "a"
      "b"
    ];
  };
  fact = head: {
    inherit head;
    relata = [ ];
  };
  twoRules =
    flip:
    let
      body = xs: if flip then reversed xs else xs;
    in
    (headed (
      map fact [
        "m"
        "n"
        "o"
        "z"
      ]
      ++ [
        (
          edge
          // {
            pos = body [
              "m"
              "z"
            ];
          }
        )
        (
          edge
          // {
            pos = body [
              "n"
              "o"
            ];
          }
        )
      ]
    )).ir;
  unsettled = headed [
    (fact "t")
    (edge // { pos = [ "t" ]; })
    {
      head = "p";
      neg = [ "q" ];
      relata = [ ];
    }
    {
      head = "q";
      neg = [ "p" ];
      relata = [ ];
    }
  ];
  # The rule edge's origin with its one literal under `sign`.
  signed =
    sign:
    a
    // {
      origins = a.origins // {
        ${k} = {
          declarations = [ ];
          facts = [ ];
          derivations = [
            {
              rule = {
                head = "h";
                pos = if sign == "pos" then [ "x" ] else [ ];
                neg = if sign == "neg" then [ "x" ] else [ ];
              };
              fired = [
                {
                  atom = "x";
                  inherit sign;
                  verdict = "true";
                }
              ];
            }
          ];
          promotions = [ ];
        };
      };
    };

  unread = throw "read";
  answers = e: (builtins.tryEval (builtins.deepSeq e true)).success;
  bombed = ir: ir // { nodes = map (n: n // { attrs = unread; }) ir.nodes; };
in
{
  flake.tests.diff = {
    test-the-edge-a-policy-admits-is-added-with-its-origin = {
      expr = diff {
        before = w;
        after = a;
      };
      expected = nothing // {
        added = {
          edges = [ (rings // { origin = i.why k; }) ];
          nodes = [ ];
        };
      };
    };

    # The origin above is a derivation, not a declaration.
    test-the-added-origin-is-the-rules = {
      expr =
        map (d: d.rule.head)
          (builtins.head
            (diff {
              before = w;
              after = a;
            }).added.edges
          ).origin.derivations;
      expected = [ "rings:hemony:bourdon" ];
    };

    # Before and after swapped: the same edge leaves, as its identity alone.
    test-swapped-operands-remove-it = {
      expr = diff {
        before = a;
        after = w;
      };
      expected = nothing // {
        removed = {
          edges = [ rings ];
          nodes = [ ];
        };
      };
    };

    test-a-snapshot-against-itself-is-empty = {
      expr = diff {
        before = a;
        after = a;
      };
      expected = nothing;
    };

    test-a-changed-origin-under-one-edge-is-listed = {
      expr = diff {
        before = a;
        after = planted;
      };
      expected = nothing // {
        originChanged.edges = [ rings ];
      };
    };

    test-a-reordered-snapshot-is-empty = {
      expr = diff {
        before = a;
        after = reordered a;
      };
      expected = nothing;
    };

    # The IR records a rule body as it was written; a body is a set, so its order is no difference.
    test-a-reordered-rule-body-is-no-changed-origin = {
      expr = {
        inherit
          (diff {
            before = a;
            after = rebodied;
          })
          originChanged
          ;
        rewritten = a.origins.${k} != rebodied.origins.${k};
      };
      expected = {
        originChanged.edges = [ ];
        rewritten = true;
      };
    };

    # Two rules of one head, both bodies rewritten, so the recorded derivations also change places.
    test-reordered-bodies-of-one-head-are-no-changed-origin = {
      expr = {
        inherit
          (diff {
            before = twoRules false;
            after = twoRules true;
          })
          originChanged
          ;
        rewritten = (twoRules false).origins != (twoRules true).origins;
      };
      expected = {
        originChanged.edges = [ ];
        rewritten = true;
      };
    };

    # The same atoms under the other sign are another origin.
    test-a-literal-with-another-sign-is-a-changed-origin = {
      expr = diff {
        before = signed "pos";
        after = signed "neg";
      };
      expected = nothing // {
        originChanged.edges = [ rings ];
      };
    };

    # An undefined atom that no edge depends on leaves the IR, and the difference says nothing of it.
    test-an-undefined-atom-with-no-edge-leaves-a-snapshot = {
      expr = {
        inherit (unsettled) undefinedAtoms;
        answer = diff {
          before = unsettled.ir;
          after = unsettled.ir;
        };
      };
      expected = {
        undefinedAtoms = [
          "p"
          "q"
        ];
        answer = nothing;
      };
    };

    # Two kinds of graph are compared by identity like any two: the same id under another node kind is
    # another node, and the shared edge is listed with its changed origin.
    test-two-kinds-of-graph-compare-by-identity = {
      expr = {
        counts = {
          addedEdges = builtins.length across.added.edges;
          addedNodes = builtins.length across.added.nodes;
          removedEdges = builtins.length across.removed.edges;
        };
        removedNodes = across.removed.nodes;
        inherit (across) originChanged;
      };
      expected = {
        counts = {
          addedEdges = 13;
          addedNodes = 14;
          removedEdges = 0;
        };
        removedNodes = [
          {
            kind = "vertex";
            id = "bourdon";
          }
          {
            kind = "vertex";
            id = "hemony";
          }
        ];
        originChanged.edges = [ rings ];
      };
    };

    test-many-rows-are-sorted-by-identity-whatever-the-source-order = {
      expr =
        let
          there = builtins.toJSON across;
          back = builtins.toJSON (diff {
            before = reordered plain;
            after = reordered a;
          });
          keys = map (
            e:
            builtins.toJSON [
              e.label
              e.src
              e.dst
            ]
          ) across.added.edges;
        in
        {
          same = there == back;
          sorted = keys == builtins.sort builtins.lessThan keys;
        };
      expected = {
        same = true;
        sorted = true;
      };
    };

    # Membership reads identities alone: no node attribute, and no origin of a removed edge.
    test-attributes-and-removed-origins-are-never-read = {
      expr = diff {
        before = bombed a // {
          origins = a.origins // {
            ${k} = unread;
          };
        };
        after = bombed w;
      };
      expected = nothing // {
        removed = {
          edges = [ rings ];
          nodes = [ ];
        };
      };
    };

    # The control: the origin of a shared edge is read, and a throwing one raises.
    test-control-a-shared-origin-is-read = {
      expr = answers (diff {
        before = a // {
          origins = a.origins // {
            ${builtins.head (builtins.attrNames w.origins)} = unread;
          };
        };
        after = a;
      });
      expected = false;
    };
  };
}
