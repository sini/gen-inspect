# `diff`: WHAT ENTERED, WHAT LEFT, AND WHAT STAYED UNDER ANOTHER RECORDED ORIGIN, between two IRs.
#
# The two arms of the example fleet differ by the one rule edge `rings:hemony:bourdon`. The refusals
# are `../tests-error.nix`'s.
{
  genInspect,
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

    # The recorded origin keeps a rule body as it was written, so a rewritten body is listed.
    test-a-rewritten-rule-body-is-a-changed-origin = {
      expr = diff {
        before = a;
        after = rebodied;
      };
      expected = nothing // {
        originChanged.edges = [
          {
            label = "enrolled";
            src = "hemony";
            dst = "full-circle";
          }
          rings
        ];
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
