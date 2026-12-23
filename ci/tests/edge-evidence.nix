# One edge key can have several independent contributors. The expected evidence
# below comes from the authored sites and bodies, never from the grouped IR.
{
  genInspect,
  genProgram,
  genScope,
  genSelect,
  ...
}:
let
  nodes = [
    "a"
    "b"
  ];
  register.v = {
    a.keep = true;
    b.keep = false;
  };
  key = builtins.toJSON [
    "l"
    "a"
    "b"
  ];
  fact = {
    head = "l:a:b";
    label = "l";
    relata = nodes;
  };
  go = {
    head = "go";
    relata = [ ];
  };
  also = {
    head = "also";
    relata = [ ];
  };
  rule = atom: fact // { pos = [ atom ]; };
  r = rule "go";
  s = rule "also";
  modelOf =
    declarations:
    genProgram.model {
      program = genProgram.program nodes declarations;
      prior = null;
      interpretation = [ ];
      complete = true;
    };
  inspect =
    targets: declarations:
    genInspect.mkInspector {
      inherit register declarations;
      relations = if targets == [ ] then { } else { l.a = targets; };
      model = modelOf declarations;
      minted = {
        nodes = { };
        edges = [ ];
      };
    };
  d = {
    site = "relations.l.a";
  };
  f = {
    head = fact.head;
    pos = [ ];
    neg = [ ];
  };
  proof = atom: {
    rule = f // {
      pos = [ atom ];
    };
    fired = [
      {
        inherit atom;
        sign = "pos";
        verdict = "true";
      }
    ];
  };
  evidence = declarations: facts: derivations: {
    inherit declarations facts derivations;
    promotions = [ ];
  };
  mixed = evidence [ d ] [ ] [ (proof "go") ];
  pair = {
    src = "a";
    dst = "b";
  };
  edge = pair // {
    label = "l";
  };
  witness = [
    [
      {
        edge = "l";
        from = "a";
        to = "b";
      }
    ]
  ];
  check =
    targets: declarations: expected:
    let
      i = inspect targets declarations;
      hasDeclaration = expected.declarations != [ ];
      hasRule = expected.derivations != [ ];
      queries =
        map
          (
            cond:
            let
              q = "SELECT src, dst FROM edge WHERE " + cond;
            in
            [
              (i.show q)
              (i.query q)
            ]
          )
          [
            "hasDeclaration = TRUE"
            "hasDeclaration = FALSE"
            "hasRule = TRUE"
            "hasRule = FALSE"
          ];
      hit =
        yes:
        if yes then
          [
            [ pair ]
            [ (pair // { inherit witness; }) ]
          ]
        else
          [
            [ ]
            [ ]
          ];
    in
    {
      expr = {
        why = i.why key;
        edges = i.facts.edges;
        rows = i.show "SELECT * FROM edge";
        inherit queries;
        set = i.query "SELECT src, dst FROM edge";
      };
      expected = {
        why = expected;
        edges = [ (edge // { origin = expected; }) ];
        rows = [
          (
            edge
            // {
              inherit hasRule hasDeclaration;
              name = key;
              why = expected;
            }
          )
        ];
        queries = map hit [
          hasDeclaration
          (!hasDeclaration)
          hasRule
          (!hasRule)
        ];
        set = [ (pair // { inherit witness; }) ];
      };
    };
  dr = inspect [ "b" ] [ go r ];
  seam = "seam:a:b";
  mintDecls = [
    go
    {
      head = seam;
      pos = [ "go" ];
      relata = {
        left = "a";
        right = "b";
      };
      promote = "seam";
    }
  ];
  model = modelOf mintDecls;
  entity = identifier: {
    inherit identifier;
    pass = 0;
    kind = "v";
    relata = { };
    content = { };
    site = "t:${identifier}";
  };
  all = genScope.mintStrata { } (
    map entity nodes ++ map (p: p // { pass = 1; }) (genProgram.ruleEdges model mintDecls).promoted
  );
  mint =
    declared:
    let
      i = genInspect.mkInspector {
        inherit register model;
        declarations = mintDecls;
        relations = if declared then { left.${seam} = [ "a" ]; } else { };
        minted = {
          nodes.${seam} = all.nodes.${seam};
          edges = builtins.filter (e: e.from == seam) all.edges;
        };
      };
      origin =
        sites:
        (evidence sites [ ] [ ])
        // {
          promotions = [
            {
              head = seam;
              inherit (all.nodes.${seam}) identity;
              derivations = [
                (
                  (proof "go")
                  // {
                    rule = {
                      head = seam;
                      pos = [ "go" ];
                      neg = [ ];
                    };
                  }
                )
              ];
            }
          ];
        };
      left = {
        src = seam;
        dst = "a";
        label = "left";
      };
      right = {
        src = seam;
        dst = "b";
        label = "right";
      };
      by = flag: i.show ("SELECT src, dst, label FROM edge WHERE " + flag + " = TRUE");
    in
    {
      expr = {
        left = i.why (
          builtins.toJSON [
            "left"
            seam
            "a"
          ]
        );
        right = i.why (
          builtins.toJSON [
            "right"
            seam
            "b"
          ]
        );
        rules = by "hasRule";
        sites = by "hasDeclaration";
        count = builtins.length i.facts.edges;
      };
      expected = {
        left = origin (if declared then [ { site = "relations.left.${seam}"; } ] else [ ]);
        right = origin [ ];
        rules = [
          left
          right
        ];
        sites = if declared then [ left ] else [ ];
        count = 2;
      };
    };
in
{
  flake.tests.edge-evidence = {
    test-site = check [ "b" ] [ ] (evidence [ d ] [ ] [ ]);
    test-rule = check [ ] [ go r ] (evidence [ ] [ ] [ (proof "go") ]);
    test-overlap = check [ "b" ] [ go r ] mixed;
    test-reversed = check [ "b" ] [ r go ] mixed;
    test-two-proofs = check [ ] [ go also r s ] (evidence [ ] [ ] [ (proof "also") (proof "go") ]);
    test-three-supports = check [ "b" ] [ s r go also ] (
      evidence [ d ] [ ] [ (proof "also") (proof "go") ]
    );
    test-repeat = check [ "b" "b" ] [ go r r ] (evidence [ d d ] [ ] [ (proof "go") (proof "go") ]);
    test-fact-rule = check [ ] [ go fact r ] (evidence [ ] [ f ] [ (proof "go") ]);
    test-rule-fact = check [ ] [ go r fact ] (evidence [ ] [ f ] [ (proof "go") ]);
    test-fact-site = check [ "b" ] [ fact ] (evidence [ d ] [ f ] [ ]);
    test-false-body = check [ "b" ] [ go s ] (evidence [ d ] [ ] [ ]);
    test-minted = mint false;
    test-minted-and-site = mint true;
    test-preserved = {
      expr = {
        kept = (dr.kept (dr.query "SELECT src, dst FROM edge WHERE hasRule = TRUE")).origins;
        selected = (dr.select genSelect.star).origins;
        removed = (dr.select (genSelect.attrs { keep = true; })).origins;
        withdrawn = (inspect [ "b" ] [ go s ]).facts.withdrawn;
        combined = dr.show "SELECT src, dst FROM edge WHERE hasRule = TRUE AND hasDeclaration = TRUE";
        mermaid = builtins.match ".*==>.*" (dr.render.mermaid { } dr.facts) != null;
        dot = builtins.match ".*style=bold.*" (dr.render.dot { } dr.facts) != null;
      };
      expected = {
        kept.${key} = mixed;
        selected.${key} = mixed;
        removed = { };
        withdrawn = { };
        combined = [ pair ];
        mermaid = true;
        dot = true;
      };
    };
  };
}
