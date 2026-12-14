# THE ADJUDICATION TABLE: THE MODEL'S ADR-0020 RECORD AS A ONE-ROW VIEW.
#
# gen-program's result record carries `adjudication`, a required field: the stable-model criterion's
# outcome on the program as constructed, and what decided it. The IR reads it and never recomputes
# it. A total (two-valued) model is labelled `two-valued`; a model with an UNDEFINED atom is labelled
# `three-valued` and the row carries the criterion's own outcome, here its refusal; a model that
# records no adjudication yields no row. The refusals (`adjudication` in `i.query`, a register kind
# named `adjudication`) are asserted by message in `ci/tests-error.nix`; the cells here are their
# live controls.
{
  genInspect,
  genProgram,
  genSelect,
  admitted,
  ...
}:
let
  A = admitted.inspector;

  # VGRS 1991 Ex 5.3's P2, `p :- not p` ("Hence P2 has no stable model"). The declaration is
  # unlabelled, so no edge reads its UNDEFINED head and the IR exists; the model's well-founded
  # value of `p` is the third one, and the criterion walks both candidates and refuses.
  oddDeclarations = [
    {
      head = "p";
      neg = [ "p" ];
      relata = [ ];
    }
  ];
  oddModel = genProgram.model {
    program = genProgram.program [ ] oddDeclarations;
    interpretation = [ ];
    prior = null;
    complete = true;
  };
  O = genInspect.mkInspector {
    register.v.a = { };
    relations = { };
    declarations = oddDeclarations;
    model = oddModel;
    minted = {
      nodes = { };
      edges = [ ];
    };
  };

  # PAST THE BUDGET: one contested atom more than gen-program's derived figure admits, so the
  # criterion is not evaluated. The row is three-valued and unsearched: `valuation` reads the
  # well-founded model, never whether a search ran.
  overDeclarations = builtins.genList (i: {
    head = "q${toString i}";
    neg = [ "q${toString i}" ];
    relata = [ ];
  }) (genProgram.stableModelBudget.contested + 1);
  Over = genInspect.mkInspector {
    register.v.a = { };
    relations = { };
    declarations = overDeclarations;
    model = genProgram.model {
      program = genProgram.program [ ] overDeclarations;
      interpretation = [ ];
      prior = null;
      complete = true;
    };
    minted = {
      nodes = { };
      edges = [ ];
    };
  };

  # A model that records no adjudication: a graph subject has no program.
  G = genInspect.fromGraph { } {
    nodes = [ "a" ];
    perLabel = { };
  };
in
{
  flake.tests.adjudication = {
    # ── THE TWO-VALUED ARM ──
    test-a-two-valued-model-reads-one-admitted-row-labelled-two-valued = {
      expr = A.show "SELECT outcome, valuation, contested, searched FROM adjudication";
      expected = [
        {
          outcome = "admitted";
          valuation = "two-valued";
          contested = 0;
          searched = false;
        }
      ];
    };
    test-the-adjudication-field-is-the-models-own-record = {
      expr = A.facts.adjudication == { model = admitted.model.adjudication; };
      expected = true;
    };

    # ── THE THREE-VALUED ARM ──
    test-a-three-valued-model-exposes-the-stable-model-refusal = {
      expr = {
        undefined = oddModel.undefinedAtoms;
        rows = O.show "SELECT outcome, valuation, contested, searched, candidatesTested FROM adjudication";
      };
      expected = {
        undefined = [ "p" ];
        rows = [
          {
            outcome = "refused";
            valuation = "three-valued";
            contested = 1;
            searched = true;
            candidatesTested = 2;
          }
        ];
      };
    };
    test-the-refusal-row-carries-the-criterions-own-reason-and-ground = {
      expr =
        O.show "SELECT criterion, reason, ground FROM adjudication" == [
          { inherit (oddModel.adjudication) criterion reason ground; }
        ];
      expected = true;
    };

    test-past-the-budget-the-row-is-not-evaluated-three-valued-and-unsearched = {
      expr = Over.show "SELECT outcome, valuation, searched, candidatesTested FROM adjudication";
      expected = [
        {
          outcome = "not-evaluated";
          valuation = "three-valued";
          searched = false;
          candidatesTested = 0;
        }
      ];
    };

    # ── THE MISSING-RECORD PATH ──
    test-a-model-with-no-adjudication-yields-no-row = {
      expr = {
        field = G.facts.adjudication;
        rows = G.show "SELECT outcome, valuation FROM adjudication";
        star = G.show "SELECT * FROM adjudication";
      };
      expected = {
        field = { };
        rows = [ ];
        star = [ ];
      };
    };

    # ── NOT A FALSE SET: the row resolves no atom, so ORDER BY and LIMIT are served ──
    test-show-orders-and-limits-the-adjudication-row = {
      expr = A.show "SELECT outcome FROM adjudication ORDER BY outcome LIMIT 1";
      expected = [ { outcome = "admitted"; } ];
    };

    # ── AN IR′ IS NOT A MODEL ──
    test-an-ir-prime-carries-no-adjudication = {
      expr =
        let
          everything = A.select genSelect.star;
          kept = A.kept (A.query "SELECT name FROM tocsin");
        in
        {
          selectField = everything.adjudication;
          selectTable = everything.tables.adjudication;
          keptField = kept.adjudication;
          keptTable = kept.tables.adjudication;
        };
      expected = {
        selectField = { };
        selectTable = { };
        keptField = { };
        keptTable = { };
      };
    };
  };
}
