# Conway 99

Follow the [repository rules](../../../AGENTS.md). Read the [current bounds](PROOF.md#current-bounds), [open steps](PROOF.md#where-to-work), [method limits](PROOF.md#limits-of-the-methods) and [prior-work comparison](docs/literature_status.md#before-starting-work). Stop there until you have selected a question. Use the [file guide](docs/file_guide.md) for that question only. PROOF.md is the current record.

## Research

- Claim the question and files. Announce shared edits, check tracked and untracked work and reread files before writing. Coordinate changes to the library root and audit.
- Preserve the locked statement, including asymmetric graphs. Identify the field, space, quantifiers and missing inequality. Explain how it changes a bound or forces a contradiction. Respect the source searches and statement checks in the repository rules.
- Use structural deductions only. No candidate enumeration, exhaustive local cases, solver searches or Lean encodings of searches. Fixed examples can test a conjecture. They cannot establish a theorem at 99.
- Search the relevant Lean declarations directly. The archive and detailed paper derivations are excluded from routine ripgrep searches. For prior-work checks, search them by the specific concept with `rg --no-ignore` and open only matching sections.

## Handoff

- Update the relevant row of PROOF.md when a bound, barrier or open step changes. State the theorem and link its Lean source. Keep unproved premises explicit. Record build, axioms and independent statement review.
- Keep one active note per question. Preserve unfinished mathematics and exact failed implications. Once a result is formalized, retain a short statement and the verification record. Move superseded derivations to the archive and update links. Avoid copying proof text or dated numerical summaries into new notes.
- Use lean/Conway99 for modules, docs for research and experiments for diagnostics. Lake includes Conway99.+. Check the module, consumers and audit coverage.
