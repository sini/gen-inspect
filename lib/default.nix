# gen-inspect — THE LIBRARY THAT INTERROGATES A MATERIALIZED gen GRAPH.
#
# A person sits down in front of an assembled graph and asks it questions: which nodes exist and of
# what kind, which edges are declared, which a rule program produced and WHY, what reaches what. A
# picture of the same materialization, with the rule's edge visibly distinct, is one output of that
# pipeline — not the ask.
#
# ── WHY A LIBRARY AND NOT A DEMO ──
# Interrogating a materialized graph is a capability every gen consumer needs, so it is shipped
# end-user surface (ADR-0015's test) at the `framework` stratum — "above the stack rather than a
# layer of it", the bucket's own gloss. ★ That label is owner-flagged as not durable, so it is a
# placement note and not a binding.
#
# ── THREE LAYERS, ONE MODEL ──
#   (c) SELECTORS — gen-select combinators: the primary programmatic API, and the GUARD sublanguage.
#   (b) PROGRAMS  — gen-program declarations on gen-scope's engine: recursion, derivation, why.
#   (a) SQL       — text: the novice surface, compiled onto b + c.
# Layer (b) is load-bearing and is NOT reachable from (c): gen-select has no fixpoint and no
# comprehension, so reachability is not expressible there. `./compile.nix` carries the measurement
# and the three-route rule that follows from it.
#
# ── IT DEFINES NO SUBSTRATE VOCABULARY, AND IT NEVER EVALUATES ──
# ADR-0035: no den or fleet word sits at a kind, label, option or error position anywhere in this
# library's text. ADR-0006: every fixpoint goes through gen-scope, the sole evaluator — this library
# READS a model that an evaluator already produced and computes none of its own, which is what makes
# that conformance true by construction rather than by inspection.
#
# ── THE SUBSTRATE ARRIVES INJECTED ──
# Only plain data crosses a gen↔gen boundary. This library takes its dependencies as VALUES and
# constructs inside the consumer's own evaluation; it re-exports none of them.
{
  prelude,
  # `graph` is gen-graph. The walk the IR's `graph` field answers is gen-scope's calculus over a lifted
  # scope (`lift` in `./materialize.nix`), so this library reads no gen-graph symbol; it stays a formal because the
  # standalone entry and the hub supply it, and retiring it touches the hub's supply.
  graph,
  select,
  # `scope` is gen-scope, the sole evaluator (ADR-0006). The program route reaches its `solve` through
  # `program`; `./compile.nix` calls gen-scope's `whyModel` directly (ADR-0014), and the standalone
  # entry (`../default.nix`) applies gen-program to it.
  scope,
  # `program` is gen-program APPLIED — like the other four, a value constructed in the consumer's own
  # evaluation. `./compile.nix` builds each `reaches` question as its declarations and solves it with
  # `program.model`, which calls gen-scope's `solve`. `./materialize.nix` takes its rule edges from
  # `program.ruleEdges`, which reads each declaration's own `label`.
  program,
}:
let
  # gen-prelude plus the seven names the copied parser and executor need and the prelude does not
  # publish. NOT nixpkgs `lib` — see `./extras.nix` for the measurement and ADR-0014 for the ground.
  lib = import ./extras.nix prelude;

  sql = import ./sql.nix { inherit lib; };
  executor = import ./executor.nix {
    inherit lib;
    genSelect = select;
  };
  materialize = import ./materialize.nix { inherit lib scope program; };
  selecting = import ./select.nix {
    inherit lib;
    inherit (materialize) lift;
  };
  compile = import ./compile.nix {
    inherit lib scope program;
    inherit (materialize) witnesses refutations;
    inherit (executor) qualifierOf canonWitness;
  };
  door = import ./door.nix {
    inherit lib compile;
    inherit (executor) qualifierOf;
  };
  render = import ./render.nix { inherit lib; };
  verdicts = import ./verdicts.nix {
    inherit lib program;
    inherit (materialize) witnesses;
  };
  differ = import ./diff.nix {
    inherit lib;
    inherit (materialize) keyOf;
  };
  inspector = import ./inspector.nix {
    inherit
      lib
      materialize
      selecting
      sql
      door
      compile
      executor
      render
      ;
    genSelect = select;
  };
in
{
  # ── MATERIALIZATION — the IR contract of `./materialize.nix` ──
  inherit (materialize) materializeIr graphSubject;

  # ── THE PROGRAMMATIC API — IR + gen-select selector → IR′ ──
  # It takes the selector library as its first argument rather than closing over the injected one, so
  # a caller composing selectors from their OWN gen-select instance matches against that instance.
  # Two instances of a selector algebra in one evaluation are two identity formulas for one position.
  selectIr = selecting.selectIr;

  # ── THE TEXT SURFACE ──
  inherit (sql) parseSql tokenize;
  inherit (compile) compile reservedNames;
  checkQuery = door.check;

  # ── THE EXECUTOR — join, projection, ORDER BY, LIMIT; selectors carry WHERE ──
  inherit (executor) evalQuery evalWitnessed astToSelector;

  # ── RENDERERS — they read the IR and never the scope ──
  render = {
    inherit (render) mermaid dot json;
  };

  # ── THE TWO READINGS THAT ANSWER WITHOUT AN INSPECTOR — a solved model atom by atom, and two IRs
  # against each other ──
  inherit (verdicts) verdicts;
  inherit (differ) diff;

  # ── THE CONSUMER'S ENTRY ──
  inherit (inspector) mkInspector fromGraph;
}
