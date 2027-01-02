# THE PER-ATOM READING OF A SOLVED MODEL: true, false, undefined or withheld, one record per atom asked.
#
# It reads a gen-program result record and builds no IR, so it answers where the inspector refuses: a
# labelled head the well-founded model leaves undefined, and a relation still growing. The edge
# list's refusals (`./materialize.nix`) are untouched, and nothing here solves.
#
# ── THE FOUR VALUES ARE NEVER MERGED ──
# The letter is `resolve`'s flag (van Antwerpen et al. 2016 §4.1). `U` is "undefined" (ADR-0020's third
# value). `T` is the model's own two-valued verdict. Under `P`, the growing relation, an atom the
# model serves is "true" and every other is "withheld" (gen-program's `withheldAtoms`). `included` is
# never read: it throws for the two answers this reading exists to report.
#
# ── EVIDENCE ──
# A derivation is `./materialize.nix`'s `witnesses`, unchanged: every rule of the atom whose whole body
# the model makes true (VGRS 1991 Def 3.3), one step, a fact's empty body included. It is offered for
# a "true" under `T` only: under `P` a negative body literal would read a "false" that a later pass may
# overturn. "none" says that no evidence is supplied here, never that none exists.
#
# ── NODES COME ONLY FROM BOUND DECLARATIONS ──
# A declaration is bound to the model when its rule is one of the model's (head, and both bodies as
# sets: gen-program's `ruleEdges` asks the same through its rule key). A rule carries no relata, so
# they are read off the declarations, and an unbound declaration names no node. Bound declarations of
# one head that disagree on relata name none.
#
# COST: the indexes over the model and the declarations are built once per `verdicts` call; each atom
# then reads its own rules and declarations alone, so N atoms cost N lookups, never N scans.
{
  lib,
  program,
  witnesses,
}:
let
  modelFields = [
    "resolve"
    "rules"
    "complete"
    "verdict"
    "trueAtoms"
    "undefinedAtoms"
    "falseAtoms"
    "withheldAtoms"
  ];

  set =
    names:
    builtins.listToAttrs (
      map (name: {
        inherit name;
        value = null;
      }) names
    );

  sortUnique = xs: lib.sort (a: b: a < b) (lib.unique xs);
  # A rule body is a set of literals on each side, so this is the identity of a body.
  bodyKey =
    r:
    builtins.toJSON [
      (sortUnique r.pos)
      (sortUnique r.neg)
    ];

  checkModel =
    model:
    let
      missing = builtins.filter (f: !(model ? ${f})) modelFields;
    in
    if !(builtins.isAttrs model) then
      throw "gen-inspect.verdicts: `model` is not a gen-program result record but a value of type ${builtins.typeOf model}"
    else if missing != [ ] then
      throw "gen-inspect.verdicts: `model` is not a gen-program result record; missing field(s): ${builtins.concatStringsSep ", " missing}"
    else
      model;

  checkDeclarations =
    declarations:
    if builtins.isList declarations then
      declarations
    else
      throw "gen-inspect.verdicts: `declarations` is a list of declarations, not a value of type ${builtins.typeOf declarations}";

  headOf =
    d:
    if builtins.isAttrs d && builtins.isString (d.head or null) then
      d.head
    else
      throw "gen-inspect.verdicts: every declaration is a set with a string `head`";

  checkAtom =
    a:
    builtins.isString a
    || throw "gen-inspect.verdicts: an atom is a string, and the list holds a value of type ${builtins.typeOf a}";

  checkAtoms =
    atoms:
    if !(builtins.isList atoms) then
      throw "gen-inspect.verdicts: the atoms are a list of strings, not a value of type ${builtins.typeOf atoms}"
    else
      builtins.seq (builtins.all checkAtom atoms) atoms;

  reading =
    { model, declarations }:
    let
      inTrue = set model.trueAtoms;
      inUndefined = set model.undefinedAtoms;
      inFalse = set model.falseAtoms;
      inWithheld = set model.withheldAtoms;
      ruleKeys = builtins.groupBy (k: model.rules.${k}.head) (builtins.attrNames model.rules);
      declared = builtins.groupBy headOf declarations;

      record =
        atom:
        let
          keys = ruleKeys.${atom} or [ ];
          rules = map (k: model.rules.${k}) keys;
          inherit (model.resolve atom) flag;
          verdict =
            if flag == "U" then
              "undefined"
            else if flag == "T" then
              model.verdict atom
            else if inTrue ? ${atom} then
              "true"
            else
              "withheld";
          derivations =
            if verdict == "true" && flag == "T" then
              witnesses {
                inherit rules;
                inherit (model) verdict;
              } (_: true) atom
            else
              [ ];
          # The head's bodies are keyed once, so a head with many rules costs one lookup per
          # declaration, never a comparison with every rule.
          bodies = set (map bodyKey rules);
          bound = builtins.filter (d: bodies ? ${bodyKey (program.rule d)}) (declared.${atom} or [ ]);
          relata = lib.unique (map (d: d.relata) bound);
        in
        {
          inherit atom verdict flag;
          inBase = inTrue ? ${atom} || inUndefined ? ${atom} || inFalse ? ${atom} || inWithheld ? ${atom};
          rules = keys;
          nodes =
            if builtins.length relata != 1 then
              [ ]
            else
              let
                r = builtins.head relata;
              in
              sortUnique (if builtins.isAttrs r then builtins.attrValues r else r);
          evidence = if derivations == [ ] then "none" else "derivation";
        }
        // (if derivations == [ ] then { } else { inherit derivations; });
    in
    atoms: {
      inherit (model) complete;
      atoms = builtins.listToAttrs (
        map (atom: {
          name = atom;
          value = record atom;
        }) (checkAtoms atoms)
      );
    };

  verdicts =
    lib.door
      {
        name = "gen-inspect.verdicts";
        required = [
          "model"
          "declarations"
        ];
      }
      (
        a:
        let
          model = checkModel a.model;
          declarations = checkDeclarations a.declarations;
        in
        builtins.seq model (
          builtins.seq declarations (reading {
            inherit model declarations;
          })
        )
      );
in
{
  inherit verdicts;
}
