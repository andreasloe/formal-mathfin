# DCF review repair: verification record

Date: 2026-12-09. Branch: `feat/dcf` in `andreasloe/formal-mathfin`.
Starting PR head: `947ac39b0e67911aa55f82b9bf6f21d520431776`.
This record covers the working-tree repair based on that commit. It does not claim that
Lean has checked the new snippets or regenerated axiom guards.

## Changes

- Seven benchmark entries consume the six terminal modules identified by Codex. They
  restate existing results and cite 11 headline declarations. No new library theorem was added.
- Regenerated `MathFin/AxiomAuditGen.lean` (1365 guards) and all three generated
  `formalization.yaml` files. Updated the README's corpus counts to 1011 entries:
  961 full, 19 library wrappers, 31 reduced cores.
- Added missing module-documentation sections, references, and tags; wrapped five long lines.
- Corrected prose about pricing recursion, nonnegative multipliers, integrable returns,
  and arbitrary deflators. Existing statements, assumptions, and proof tokens are unchanged
  after removing comments and whitespace. The generated axiom audit is intentionally excluded
  from that comparison.
- Added a mailmap entry connecting the commit spelling `Andreas Loeffler` to the existing
  copyright/README spelling `Andreas Löffler`, preserving contributor credit.
- Recorded the three independent read-only review agents' findings and source-checked
  synthesis in `docs/values-review.md`. Maintainer adjudication remains outstanding;
  the record explicitly does not claim maintainer approval.

## Checks actually run

The Docker image could not be installed, so the Python gates were run diagnostically with
Python 3.12 and pytest in a temporary virtual environment, not in the prescribed container.
No host Lean backend was substituted.

| Check | Result |
| --- | --- |
| `python -m pytest tests/ -q` | 171 passed, 1 skipped, 1 failed. The only remaining failure is `test_every_benchmark_entry_has_a_ledger_row`: the seven new entries have no verified rows yet. |
| `python3 -m tools.verify.ledger status` | 964 fresh, 40 stale, 7 missing. The 40 stale entries reproduce the original review finding. |
| `python3 -m tools.verify.ledger verify` | Aborted on the first request: connection refused at the unavailable REPL daemon. 0 verified, 0 Lean failures observed, 47 not attempted. No ledger rows were written. |
| `python3 -m tools.verify.ratchet check` | Passed; baselines unchanged. |
| `python3 -m tools.verify.doc_standard` | Passed; all missing-section/tag/source counts are zero. |
| `python3 -m tools.verify.axiom_audit_gen --write` | Generated 1365 guards; generated-file freshness is covered by the passing Python gate. This is not execution of the guards. |
| `python3 -m tools.formalization_yaml --check` | Passed for all three reports. |
| `python3 -m tools.verify.coverage_report` | Completed; counts agree with the README. |
| `git diff --check` | Passed. |
| Existing Lean code comparison | Comment-stripped, whitespace-normalized contents match the starting commit for every modified content module. |
| `python3 -m tools.verify.blueprint_issues check --branch` | Failed with 50 problems against the live upstream tracker. The checker hardcodes `formal-applied-math/formal-mathfin`; it reports newer node names absent from this older branch and two frontier nodes whose issues are now closed. This repair changes no blueprint or issue-mapping inputs. |

## Environment blocker

The managed Docker daemon was reachable (version 29.9.2, rootless, `vfs` storage).
The prescribed command was:

```sh
docker --host=unix:///var/run/docker.sock compose -f docker/docker-compose.yml pull verify
```

While downloading/extracting the published image, the selected Cloud environment's 7.9-GB
filesystem reached 100% usage with zero available space. This also caused temporary-file errors
in a concurrent diagnostic Python run; those results were discarded. The pull was interrupted
(exit 130), Docker released its temporary data, and the filesystem returned to about 7.4 GB free.
The final Python run above was repeated after space was restored.

No Docker image was built locally, no host Lean verification was used, and no ledger evidence
was fabricated. No containers or image remain from the failed pull.

## Remaining verification

A machine with enough image/build storage, or the prescribed GitHub runner workflow on
`feat/dcf`, must complete these steps before the repair is called verified:

1. Build on the pinned Lean/Mathlib/BrownianMotion versions and execute both axiom audits.
2. Reverify all 40 stale and seven missing ledger entries using the existing infrastructure;
   retain only successful rows emitted by that verifier.
3. Run the full Python gates again with the resulting ledger and check ledger freshness.
4. Generate the declaration/frontier indexes and run the index-dependent ratchet checks.
5. Replay changed modules through the kernel according to the existing CI workflow.
6. Review the 50 live blueprint/tracker discrepancies against the branch's older base; do not
   alter mathematical content or unrelated upstream issues merely to hide this mismatch.

At the time of this initial record, no push, workflow dispatch, merge, upstream PR, reviewer
request, or external comment had been made.

## Integration follow-up

Date: 2026-12-10. The trusted `main` tip `852fdd3acc03bea6f548bb306836930de10e15a1`
was merged into `feat/dcf` as `abe40baef1b9465fd5304b5c03cff948350539ef`. The merge has
both the feature head and `main` as parents. Conflicts were resolved in the contributor
map, generated audit/reports, README, values-review log, and verification ledger. The
ledger used its documented semantic merge, not a hand-selected text merge.

| Check | Result |
| --- | --- |
| Pinned daemon build | Startup build completed successfully: 20,427 jobs; Lean 4.36.0. |
| `python3 -m tools.verify.axiom_audit_gen --check` | Passed after regeneration for the merged 1033-entry corpus; the generated audit was built with the project. |
| `python3 -m tools.formalization_yaml --check` | Passed for all three generated reports. |
| `python3 -m tools.verify.doc_standard` | Passed; missing sections, tags, and cited sources are all zero. |
| `python3 -m tools.verify.ratchet check` | Passed; no baseline was raised. |
| `python3 -m tools.verify.ledger adopt HEAD^1 HEAD^2` | Adopted 558 existing rows only where their input hashes match the merged tree; 24 entries remained missing. |
| `python3 -m tools.verify.ledger verify --stale` | 24/24 missing entries passed through the pinned `lean-repl` daemon, including `mf-dcf-constant-cost-counterexample`; 0 failed or unattempted. |
| `python3 -m tools.verify.ledger status` | 1033 fresh, 0 stale, 0 missing. |
| `python3 -m pytest tests/ -q` | 176 passed, 1 skipped. |
| `python3 -m tools.verify.coverage_report` | 1033 total; 983 full, 19 library wrappers, 31 reduced cores, 0 placeholders. |
| `git diff --check` | Passed. |
| CodeQL | 0 Python or JavaScript alerts. |
| Secret scan | No secrets detected in the 143 files changed by the integration. |

`python3 -m tools.verify.blueprint_issues check --branch` did not complete: its live
`gh api` issue fetch returned a nonzero exit status in this environment. No blueprint or
issue mapping was changed to work around that external dependency.
