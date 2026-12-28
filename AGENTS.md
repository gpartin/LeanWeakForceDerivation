## Required before starting any Lean proof or derivation

Native authority for this project is the exact C19Core revision in `lakefile.toml`. Use only C19Core for the active Ψ–χ action, fields, force, stencil, and synchronous update. LeanDirac is a downstream source of derived free-sector readouts; its retained `NativeAction` is a scoped comparison, not the active native law. Check that the effective Lake C19Core checkout and the LeanDirac dependency resolve to the same declared revision before using a theorem. Keep comparisons explicit and never convert a free-sector result into an occupied or nonlinear claim by name alone.

Before submitting any C19 derivation's LeanPool port, run C19Workspace's
`python -X utf8 leanpool_precheck.py --pool <LeanPool checkout> --project <LeanPool module>`
against the exact proposed PR branch. It checks the project build, the card's
challenge/submission theorem pairs, the declaration and style linters, and
LeanPool's static repository quality check. Re-run it after every port change.
Use `--full-pool` with a complete LeanPool build cache for the whole-pool audit.

Run proof discovery before designing a new proof, adding a lemma, restarting
an open stage, or proposing that a mathematical result is missing. Repeat on
a changed goal, checkout, source revision or handoff. From C19Workspace use

```sh
python -X utf8 c19.py before <owner-repository> "<precise goal or registered problem ID>"
```

Use the real owner repository name, including `leanrhdetivation` for LeanRHDerivation.
Read the generated `local/research/preflight/<owner-repository>.md` and the
provider sources, including counterexamples. Review the public snapshot for
newer work with `python -X utf8 c19.py scan --mode public --refresh` when
online, then `python -X utf8 c19.py search "<goal>" --mode public`. If offline,
record the coverage gap. A missing checkout or failed search does not show a
theorem is absent. Register new repositories and run the check again.

Before writing a proof, record in the working plan the closest declarations,
their exact revisions and whether to import, generalize or prove a missing
implication. Check the action, field types, units, background, quantifiers,
history, readout and limiting assumptions. Use `#check` and compile an actual
application in the receiving environment before claiming reuse. A shared
keyword, a name gloss, cached object or similar statement is only a lead.
Never combine separate existential witnesses as one history without proof.

After a result, update relevant open questions and counterexamples, rerun
the owner audit, refresh local discovery, check downstream consumers with
`python -X utf8 c19.py impact <qualified-name>`, and pin any changed
dependency explicitly. Keep LeanPool downstream and independent. Discovery
adds no dependency to a proof library. Preserve all existing project-specific
instructions, historical proof boundaries and framework locks.
