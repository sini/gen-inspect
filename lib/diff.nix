# WHAT MOVED BETWEEN TWO SNAPSHOTS OF AN IR: which edges and nodes entered, which left, and which edges
# stayed but record a different origin. It reads two values `materializeIr` already built and solves
# nothing.
#
# ── IDENTITY ──
# An edge is its IR key, `[label,src,dst]`; a node is `[kind,id]`. Membership is by identity alone:
# node attributes are never read, and a shared edge whose recorded origin differs is listed under
# `originChanged` and nowhere else. An added edge carries `after`'s origin, copied; a removed row is
# its identity and nothing more. Each list is sorted by identity, so the answer does not move with
# declaration order.
#
# ── NEVER ABSENCE FOR AN UNSETTLED ANSWER ──
# An undefined or incomplete model has no IR: `materializeIr` refuses it (gen-program's `ruleEdges`).
# This reading forces each operand's `origins`, which is where that refusal lives, and catches nothing.
#
# It is a difference of membership and recorded origin, not of configurations: nothing is claimed about
# outputs, and an empty answer says nothing about two evaluations sharing a result.
{
  lib,
  keyOf,
}:
let
  fields = [
    "nodes"
    "edges"
    "origins"
  ];

  operand =
    side: ir:
    let
      missing = builtins.filter (f: !(ir ? ${f})) fields;
    in
    if !(builtins.isAttrs ir) then
      throw "gen-inspect.diff: `${side}` is not a snapshot with ${builtins.concatStringsSep ", " fields} but a value of type ${builtins.typeOf ir}"
    else if missing != [ ] then
      throw "gen-inspect.diff: `${side}` is not a snapshot; missing field(s): ${builtins.concatStringsSep ", " missing}"
    else
      builtins.seq ir.origins ir;

  nodeKeyOf =
    n:
    builtins.toJSON [
      n.kind
      n.id
    ];

  index =
    key: rows:
    builtins.listToAttrs (
      map (row: {
        name = key row;
        value = row;
      }) rows
    );

  # The rows of `a` whose identity `b` lacks, in identity order.
  without = a: b: builtins.attrValues (builtins.removeAttrs a (builtins.attrNames b));

  edgeRow = e: { inherit (e) label src dst; };
  nodeRow = n: { inherit (n) kind id; };

  compare =
    before: after:
    let
      beforeEdges = index keyOf before.edges;
      afterEdges = index keyOf after.edges;
      beforeNodes = index nodeKeyOf before.nodes;
      afterNodes = index nodeKeyOf after.nodes;
    in
    {
      added = {
        edges = map (e: edgeRow e // { origin = after.origins.${keyOf e}; }) (
          without afterEdges beforeEdges
        );
        nodes = map nodeRow (without afterNodes beforeNodes);
      };
      removed = {
        edges = map edgeRow (without beforeEdges afterEdges);
        nodes = map nodeRow (without beforeNodes afterNodes);
      };
      originChanged.edges = map (k: edgeRow beforeEdges.${k}) (
        builtins.filter (k: before.origins.${k} != after.origins.${k}) (
          builtins.attrNames (builtins.intersectAttrs afterEdges beforeEdges)
        )
      );
    };

  diff =
    lib.door
      {
        name = "gen-inspect.diff";
        required = [
          "before"
          "after"
        ];
      }
      (
        a:
        let
          before = operand "before" a.before;
          after = operand "after" a.after;
        in
        builtins.seq before (builtins.seq after (compare before after))
      );
in
{
  inherit diff;
}
