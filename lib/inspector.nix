# mkInspector — THE CONSUMER'S FLAKE OUTPUT, BOUND TO ONE SUBJECT.
#
# The library publishes PURE FUNCTIONS ONLY — no app, no CLI. The human entries are the nix ones:
#
#   nix eval --json .#inspect --apply 'i: i.query "SELECT src, dst FROM edge WHERE label = '\''rings'\''"'
#   nix eval --raw  .#inspect --apply 'i: i.render.mermaid { } i.facts'
#   nix repl .#
#
# ★ ONE DOOR, BOTH ENTRIES THROUGH IT. `query` is the only text stage and every refusal it raises is
# an evaluation error, so `nix eval` and `nix repl` surface the same refusal with the same message by
# construction rather than by two code paths agreeing.
#
# ★ A FIXED MENU OF DEMO QUERIES WOULD FAIL THIS COMPONENT'S ACCEPTANCE BY CONSTRUCTION. The exit is
# a person running a query OF THEIR OWN CHOOSING, so `query` takes arbitrary text and the doors are
# what make an unanticipated query either answer or refuse by name.
{
  lib,
  genSelect,
  materialize,
  selecting,
  sql,
  door,
  compile,
  executor,
  render,
}:
let
  keep =
    ir: rows:
    let
      named = builtins.concatMap (r: builtins.concatLists r.witness) rows;
      nodeKeys = lib.listToAttrs (
        map (k: lib.nameValuePair (builtins.toJSON k) null) (builtins.filter (k: k ? id) named)
      );
      edgeKeys = lib.listToAttrs (
        map (
          k:
          lib.nameValuePair (materialize.keyOf {
            label = k.edge;
            src = k.from;
            dst = k.to;
          }) null
        ) (builtins.filter (k: k ? edge) named)
      );
      isKeptNode = kind: id: nodeKeys ? ${builtins.toJSON { inherit kind id; }};
      nodes = builtins.filter (n: isKeptNode n.kind n.id) ir.nodes;
      edges = builtins.filter (e: edgeKeys ? ${materialize.keyOf e}) ir.edges;
      ids = map (n: n.id) nodes;
      known = lib.listToAttrs (map (id: lib.nameValuePair id null) ids);
      # The IR′'s domain, which is the vertex set `lift` is given: the kept node ids plus every kept
      # edge's endpoints (the relata domain `compile` reads). Lifting over the node ids alone drops
      # every edge whose source is not a named node.
      vertices =
        ids
        ++ builtins.attrNames (
          lib.listToAttrs (
            map (n: lib.nameValuePair n null) (
              builtins.filter (n: !(known ? ${n})) (
                builtins.concatMap (e: [
                  e.src
                  e.dst
                ]) edges
              )
            )
          )
        );
    in
    ir
    // {
      inherit nodes edges;
      origins = lib.filterAttrs (k: _: edgeKeys ? ${k}) ir.origins;
      # No witness names a withdrawn key (`i.query` refuses the table), so the IR′ keeps none: the
      # field and the table are emptied together.
      withdrawn = { };
      # An IR′ is not a model and was not adjudicated, so it carries no adjudication row.
      adjudication = { };
      tables =
        lib.mapAttrs (
          kind: rows: if kind == "edge" then rows else lib.filterAttrs (id: _: isKeptNode kind id) rows
        ) ir.tables
        // {
          edge = lib.filterAttrs (k: _: edgeKeys ? ${k}) ir.tables.edge;
          withdrawn = { };
          adjudication = { };
        };
      graph = materialize.lift (lib.genAttrs ir.labels (
        label: id: map (e: e.dst) (builtins.filter (e: e.label == label && e.src == id) edges)
      )) vertices;
    };

  # The pipeline of §2.4, left to right, with nothing between the stages:
  #   scope → materializeIr → IR → select | (parse → door → compile → executor) → IR′ → render
  mkInspector =
    subject:
    let
      facts = materialize.materializeIr subject;
    in
    {
      inherit facts;

      # THE TEXT ENTRY. `door` before `compile` is the design's order and it is load-bearing: the
      # door refuses an unknown name off the IR's own known sets, and defers a reserved name so
      # `compile` can refuse it as a CONSTRUCT rather than as a typo. `compile` hands the executor
      # the IR's tables plus the program route's relations, and the AST pointed at them.
      #
      # It answers SPJRU with why-provenance: one row per distinct projected tuple, each carrying
      # `witness`, its minimal witness sets over the IR's node and edge keys. `witness` is computed
      # only when forced, and forcing it is potentially exponential. ORDER BY, LIMIT and LEFT JOIN
      # are refused by name and answered by `show`.
      query =
        text:
        let
          routed = compile.compile (door.check (sql.parseSql text) facts) facts;
        in
        executor.evalWitnessed routed.annotations routed.ast routed.tables;

      # THE DISPLAY ENTRY: the whole pipeline, ORDER BY, LIMIT and LEFT JOIN included, returning the
      # selected columns only. It neither builds nor reads a witness.
      show =
        text:
        let
          routed = compile.compile (door.check (sql.parseSql text) facts) facts;
        in
        executor.evalQuery routed.ast routed.tables;

      # THE IR′ AN ANSWER NEEDS: the IR restricted to the node and edge keys named in any row's
      # witness (Cheney, Chiticariu & Tan 2009 §2: a witness `I′ ⊆ I` has `t ∈ Q(I′)`, and the
      # witnesses of a monotone query are closed upward, so their union is one). Unlike `select`, a
      # kept edge does NOT need both endpoints kept: the witness names what the answer needs, and an
      # unregistered endpoint is still a vertex of the lifted graph.
      kept = rows: keep facts rows;

      # THE DERIVATION OF ONE ATOM: an IR key's `origin`, or a `reaches` atom's one-step witnesses.
      why = compile.why facts;

      # ITS DUAL, THE REFUTATION OF ONE ATOM THAT DOES NOT HOLD: a withdrawn edge key's refutations,
      # or a `reaches` atom's rules, each with the body literals false in the model.
      whyNot = compile.whyNot facts;

      # THE PROGRAMMATIC ENTRY — the same path with no text stage, and therefore no door: a selector
      # is a VALUE built from gen-select's constructors, so there is no name to mistype and nothing
      # for a known-set comparison to do. Its result is an IR′, which is why it composes with
      # `render` and with itself.
      select = selector: selecting.selectIr genSelect selector facts;

      # The AST, for a caller that wants the parse without the run.
      parse = sql.parseSql;

      render = {
        inherit (render) mermaid dot json;
      };
    };

  # The refusal is `materializeIr`'s and it is reached here by FORCING the subject's field check — a
  # non-scope must fail at `mkInspector`, not at whichever attribute a consumer happens to read
  # first. `facts.labels` is the cheapest field that cannot be produced without the whole subject.
  checked =
    subject:
    let
      i = mkInspector subject;
    in
    builtins.seq i.facts.labels i;
in
{
  mkInspector = checked;
  # The degenerate case, through the explicit wrapper rather than a shape probe: a probe would
  # silently accept a graph as a scope and answer about an empty program, so the missing-field
  # refusal that `materializeIr` raises stays NAMED for everything that is neither.
  fromGraph = materialize.fromGraphWith checked;
}
