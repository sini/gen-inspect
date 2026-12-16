# Standalone (non-flake) entry — the L1 shim. Flake consumers should use the `.lib` output.
#
# THREE CHANNELS, ONE PRECEDENCE, AND NONE OF THEM IS A PROBE. A named formal per dependency wins;
# the `inputs` bag is next, tested by attrset membership so a supplied-but-throwing value throws as
# ITSELF rather than falling back; the default is resolved from `./flake.lock`, read as local data.
# An argument this root does not declare is refused by name through the shared check
# (`prelude.checkOptions`), catchably and before any other dependency is forced: loud, never a
# silent drop. The accepted set is the root's own formals (`functionArgs entry`), so it cannot
# drift from them. The check reaches top-level names only: the `inputs` bag is open, so a bag key
# naming no dependency is not refused and that dependency keeps its default.
#
# THE PIN SOURCE IS THE ROOT `flake.lock`, NOT `ci/flake.lock` (ADR-0037 as amended 2026-09-15): a
# library's dependency graph and its test/oracle graph are SEPARATE, and the second must not enter
# the first.
#
# `src` AND `dep` ARE FORMALS, NOT `let` BINDINGS, AND THAT IS THE INJECTABLE RESOLVER SEAM. `src`
# is the only expression here that fetches; everything else reads the lock as data. A caller
# supplying `src = segs: throw "…"` therefore makes fetching IMPOSSIBLE for that application rather
# than merely absent. A `dep` bound in the `let` below would close over the `let`'s `src`, so the
# override would silently do nothing and the shim would fetch anyway, at rc 0.
#
# The `let` is OUTSIDE the lambda because a formal's default is evaluated in the FORMAL scope, which
# does not see a `let` in the body.
let
  lock = builtins.fromJSON (builtins.readFile ./flake.lock);
  # A direct edge IS the node key; a `follows` value is a PATH resolved segment by segment from this
  # lock's own root. Never by indexing `lock.nodes.<label>` — a last-segment shortcut reads a
  # different node wherever a lock aliases a key. IT TAKES ITS LOCK AS AN ARGUMENT so that a cell
  # can drive this exact binding on a fixture where the two rules disagree by construction; a
  # resolver closed over this library's own lock could only ever be compared against a second copy
  # of itself. This is the ONE declaration of the rule in this repository.
  resolve =
    lock:
    let
      following =
        node: inp:
        let
          v = (lock.nodes.${node}.inputs or { }).${inp};
        in
        if builtins.isString v then v else builtins.foldl' following lock.root v;
    in
    segs: builtins.foldl' following lock.root segs;
  # `fetch` IS THE SHIM'S WHOLE PATH-TO-STORE-PATH CONCERN, AND IT LEAVES THROUGH `wire`'s RECORD:
  # the resolver above, `node` (that resolver on this lock) and `locked` (a node's store path), so the
  # entry cells drive these exact bindings rather than a transcription of them.
  fetch = {
    inherit resolve;
    node = resolve lock;
    # A locked node's store path through the FIXED-OUTPUT form: once that path is valid, Nix returns it
    # without consulting its tarball cache. In a READ-WRITE evaluation `builtins.path` makes it valid:
    # upstream Nix, and Determinate with lazy trees on, leave a bare `fetchTarball` result unregistered,
    # so after `tarball-ttl` they re-check the URL on every eval (den #808). The fetch's own result is
    # what is returned: a read-only evaluation (`nix-instantiate --eval`) registers nothing, and
    # Determinate refuses to read the unregistered path `builtins.path` names there. `github` only, over
    # its exact key set; anything else refuses by name rather than falling back to `fetchTree`.
    locked =
      locked:
      if
        builtins.attrNames locked == [
          "lastModified"
          "narHash"
          "owner"
          "repo"
          "rev"
          "type"
        ]
        && locked.type == "github"
      then
        let
          tarball = builtins.fetchTarball {
            url = "https://github.com/${locked.owner}/${locked.repo}/archive/${locked.rev}.tar.gz";
            sha256 = locked.narHash;
          };
        in
        builtins.seq (builtins.path {
          name = "source";
          sha256 = locked.narHash;
          path = tarball;
        }) tarball
      else
        throw "gen-inspect: a locked node of type `${toString (locked.type or null)}` with attributes ${toString (builtins.attrNames locked)} has no fixed-output form here; refusing rather than falling back to fetchTree";
  };
  accepted = builtins.attrNames (builtins.functionArgs entry);
  entry =
    {
      inputs ? { },
      src ? segs: fetch.locked lock.nodes.${fetch.node segs}.locked,
      # `import p { }` is the ONE call text that answers every gen dependency alike: a
      # zero-dependency member's root is a NULLARY FUNCTION and not a bare value, so there is no second
      # shape here to dispatch on.
      dep ? segs: import (src segs) { },
      # `wire` IS THE THIRD SEAM, AND IT IS THE ONLY CHANNEL THIS FILE HAS FOR PUBLISHING ANYTHING
      # OUTWARD. Nix publishes WHETHER a formal has a default and never WHAT it is — a formal is an
      # INPUT channel and cannot carry a value out — so the one place a formal NAME and its resolved
      # PATH are both in scope is this file's argument TO `wire`, and the same argument is what carries
      # `fetch` and `lock` out. A cell injecting `dep = segs: segs` alongside `wire = args: args` reads this
      # shim's own formal-to-path map AND its own resolver, with nothing fetched and no path and no fold
      # restated by hand. The record destructures with no `...`, so a drifted body shape is a loud error
      # at the default rather than a silent drop.
      wire ?
        {
          deps,
          fetch,
          lock,
        }:
        import ./lib deps,
      prelude ? inputs.gen-prelude or (dep [ "gen-prelude" ]),
      graph ? inputs.gen-graph or (dep [ "gen-graph" ]),
      select ? inputs.gen-select or (dep [ "gen-select" ]),
      scope ? inputs.gen-scope or (dep [ "gen-scope" ]),
      # ★ A MEMBER THAT DEPENDS ON AN UNAPPLIED MEMBER TAKES IT APPLIED, AND ITS DEFAULT NAMES ITS
      # SIBLING FORMALS. gen-program's root is unapplied: it takes `prelude` and `scope`. `dep` would be
      # `import (src [ "gen-program" ]) { }`, which fetches gen-program's OWN locked gen-scope and puts a
      # second substrate instance in one evaluation. A formal's default may name a sibling formal, so the
      # default applies gen-program to THIS root's `prelude` and `scope` instead. This is the pattern for
      # every member whose dependency is an unapplied member.
      #
      # The standalone path builds its own instance here, so a standalone evaluation that also reaches
      # the hub's roster holds TWO gen-program instances. The flake path through the hub holds one.
      program ? inputs.gen-program or (import (src [ "gen-program" ]) { inherit prelude scope; }),
      ...
    }@args:
    # THE CHECK RUNS FIRST, with this root's own resolved `prelude`, so an unknown argument is refused
    # before `forced` resolves or fetches any other dependency.
    builtins.seq (prelude.checkOptions "gen-inspect" accepted args) (
      # THE BODY IS EAGER, AND THAT IS WHAT MAKES THE ENTRY CELL TOTAL RATHER THAN PARTIAL. `forced` forces
      # every wired dependency to WHNF before `./lib` sees it, so a default that cannot resolve is loud AT
      # THE BOUNDARY rather than wherever a consumer first reaches an attribute. Without it a force of this
      # root reaches only the dependencies the published surface happens to be derived from — and
      # `builtins.deepSeq` cannot make up the difference, because it does not enter a lambda.
      #
      # THE FORCE STOPS AT WHNF DELIBERATELY: `builtins.seq` of an attrset does not force its members, so
      # this reaches each dependency's root VALUE and never a member of it.
      let
        deps = {
          inherit
            prelude
            graph
            select
            scope
            program
            ;
        };
        forced = builtins.deepSeq (builtins.mapAttrs (_: builtins.typeOf) deps) null;
      in
      builtins.seq forced (wire {
        inherit deps fetch lock;
      })
    );
in
entry
