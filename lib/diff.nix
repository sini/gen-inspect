# WHAT MOVED BETWEEN TWO SNAPSHOTS OF AN IR: which edges and nodes entered, which left, and which edges
# stayed but record a different origin. It reads two values `materializeIr` already built and solves
# nothing.
#
# ── THE ORDER OF A RULE BODY IS NOT A DIFFERENCE ──
# A body is a set of literals, and `materializeIr` records it as it was written. Two origins that are
# unequal as records are compared again with each derivation's literals taken as a set, each with its
# sign, and the derivations in one order. Only a pair that already differs is rebuilt.
#
# ── IDENTITY ──
# An edge is its IR key, `[label,src,dst]`; a node is `[kind,id]`. Membership is by identity alone:
# node attributes are never read, and a shared edge whose recorded origin differs is listed under
# `originChanged` and nowhere else. An added edge carries `after`'s origin, copied; a removed row is
# its identity and nothing more. Each list is sorted by identity, so the answer does not move with
# declaration order.
#
# ── THE REFUSALS OF `ruleEdges` REACH THE CALLER ──
# `materializeIr` refuses an undefined labelled or promoted head, and a growing relation with one
# (gen-program's `ruleEdges`). This reading forces each operand's `origins`, which is where that
# refusal lives, and catches nothing. An atom no edge or node depends on may be undefined, or a
# relation with no such declaration still growing, and the IR exists: the difference is then over its
# edges and nodes alone, and says nothing about those atoms (`verdicts` does).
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

  literalSet = xs: lib.sort (a: b: a < b) (lib.unique xs);
  derivationSet =
    ds:
    lib.sort (a: b: a < b) (
      map (
        d:
        builtins.toJSON {
          rule = d.rule // {
            pos = literalSet d.rule.pos;
            neg = literalSet d.rule.neg;
          };
          fired = literalSet (
            map (
              l:
              builtins.toJSON [
                l.sign
                l.atom
                l.verdict
              ]
            ) d.fired
          );
        }
      ) ds
    );
  # An origin with every body read as a set. A field the record does not carry is left absent.
  unordered =
    origin:
    origin
    // lib.optionalAttrs (origin ? derivations) { derivations = derivationSet origin.derivations; }
    // lib.optionalAttrs (origin ? promotions) {
      promotions = map (p: p // { derivations = derivationSet p.derivations; }) origin.promotions;
    };
  changed = a: b: a != b && unordered a != unordered b;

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
        builtins.filter (k: changed before.origins.${k} after.origins.${k}) (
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
