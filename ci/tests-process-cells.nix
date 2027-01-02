# One process per arm: `solve` forces a model over one head with `count` rules, and `read` also renders
# that head's whole record. The read's cost is their difference (`./tests-process.nix`).
{
  arm,
  count,
  genPreludeSrc,
  genGraphSrc,
  genIdentitySrc,
  genScopeAlgebraSrc,
  genScopeSrc,
  genProgramAlgebraSrc,
  genProgramSrc,
  libSrc,
}:
let
  prelude = import "${genPreludeSrc}" { };
  graph = import "${genGraphSrc}" { inherit prelude; };
  identity = import "${genIdentitySrc}/lib";
  scope = import "${genScopeSrc}" {
    inherit prelude graph identity;
    algebra = import "${genScopeAlgebraSrc}/lib";
  };
  program = import "${genProgramSrc}" {
    inherit prelude scope identity;
    algebra = import "${genProgramAlgebraSrc}/lib";
  };
  inspect = import libSrc {
    inherit
      prelude
      graph
      scope
      program
      ;
    select = null;
  };
  relata = [
    "a"
    "b"
  ];
  declarations = builtins.genList (i: {
    head = "h";
    pos = [ "f${toString i}" ];
    inherit relata;
  }) (builtins.fromJSON count);
  model = program.model {
    prior = null;
    program = program.program relata declarations;
    interpretation = [ ];
    complete = true;
  };
  solved = builtins.deepSeq [
    model.trueAtoms
    model.falseAtoms
    (builtins.attrNames model.rules)
    declarations
  ] true;
  record = (inspect.verdicts { inherit model declarations; } [ "h" ]).atoms.h;
in
if arm == "solve" then
  solved
else
  builtins.seq solved (builtins.deepSeq record (builtins.length record.rules))
