# THE PER-PROCESS RUNNER: each arm of `tests-process-cells.nix` in its own evaluator process, its
# thunk count read from the evaluator's statistics. A cost is a property of one process and of the
# evaluator that ran it, so this is a program under the `nix-instantiate` on PATH
# (`ci --tests-process`, in every CI column) and never a check.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" (''
        set -euo pipefail
        export PATH=${
          pkgs.lib.makeBinPath [
            pkgs.coreutils
            pkgs.gnugrep
            pkgs.gnused
            pkgs.jq
          ]
        }:$PATH
        TMPDIR=$(mktemp -d)
        export TMPDIR
        trap 'rm -rf "$TMPDIR"' EXIT
        echo "evaluator: $(nix-instantiate --version | sed -n 1p)"
        # A thunk count is defined only for a serial run (gen-harness `lib.serialEval`).
        # shellcheck disable=SC1091
        source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
        serialEvalOptions "$(command -v nix-instantiate)" || {
          echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
          exit 2
        }
        export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log

        # <arm> <count> <value>: one process, exit 0 and the value; leaves its thunk count in `thunks`.
        measure() {
          val=$(NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats" nix-instantiate "''${SERIAL_EVAL[@]}" \
            --eval --strict --readonly-mode \
            --argstr arm "$1" --argstr count "$2" \
            --argstr genPreludeSrc ${inputs.gen-prelude} \
            --argstr genGraphSrc ${inputs.gen-graph} \
            --argstr genIdentitySrc ${inputs.gen-scope.inputs.gen-identity} \
            --argstr genScopeAlgebraSrc ${inputs.gen-scope.inputs.gen-algebra} \
            --argstr genScopeSrc ${inputs.gen-scope} \
            --argstr genProgramAlgebraSrc ${inputs.gen-program.inputs.gen-algebra} \
            --argstr genProgramSrc ${inputs.gen-program} \
            --argstr libSrc ${../lib} \
            ${./tests-process-cells.nix})
          [ "$val" = "$3" ] || { echo "tests-process: FAILED at $1-$2: expected $3, got '$val'" >&2; exit 1; }
          thunks=$(jq -er .nrThunks "$TMPDIR/stats")
          rm "$TMPDIR/stats"
        }

        # ONE HEAD WITH MANY RULES: what reading its record costs, at 64, 256 and 1024 rules. The
        # second step is four times the first when the cost is linear, sixteen when it is a square.
        reads=()
        for count in 64 256 1024; do
          measure solve "$count" true
          solve=$thunks
          measure read "$count" "$count"
          reads+=($((thunks - solve)))
          echo "one-head-$count: $((thunks - solve)) thunks to read the record"
        done
        first=$((reads[1] - reads[0]))
        second=$((reads[2] - reads[1]))
        [ "$first" -gt 0 ] || { echo "tests-process: CONTROL FAILED: the read does not grow with the rules" >&2; exit 2; }
        [ "$second" -lt $((5 * first)) ] || {
          echo "tests-process: FAILED: reading one head's record is not linear in its rules ($second over $first)" >&2
          exit 1
        }
        echo "tests-process: 6 processes, linear ($second over $first)"
      '');
    };
}
