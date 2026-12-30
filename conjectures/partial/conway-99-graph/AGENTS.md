# Conway 99

Read the [repository rules](../../../AGENTS.md), then the [current bounds and open steps](PROOF.md#current-bounds) and [prior-work comparison](docs/literature_status.md#before-starting-work). Use the [file guide](docs/file_guide.md) to find existing work. Older notes describe the state when written. Take the current numerical bounds from PROOF.md.

## Before editing

- Claim a specific mathematical question and files. Announce shared edits to the other Conway workers. Check the working tree including untracked files before creating a module. Re-read shared files immediately before editing and preserve concurrent work.
- Keep the locked statement on all graphs, including those with trivial automorphism group. State the field, space, quantifiers and exact inequality you aim to change. Explain how it improves a bound or forces a contradiction.
- Start with the [open steps](PROOF.md#where-to-work) and check the [limits](PROOF.md#limits-of-the-methods). For a different route, identify the new implication it supplies. Follow the repository source and statement checks before new proof work.
- Use structural deductions only. No candidate enumeration, exhaustive local cases, solver searches or Lean encodings of searches. Historical programs are retained for provenance. Computations on fixed comparison graphs can diagnose a guess. They cannot establish a theorem at 99.

## When handing off

- Keep Lean modules under lean/Conway99, notes under docs and diagnostics under experiments. Lake includes Conway99.+. Check the specific module, its consumers and the audit coverage. Coordinate edits to Conway99.lean and Audit.lean.
- Record the exact result or failed implication in the topic note. Distinguish a proved implication from an open premise. For checked results record the theorem, build, axioms and independent statement review under the repository rules.
- Update the relevant row of [PROOF.md](PROOF.md) when a bound, barrier or open step changes. Link the source and preserve earlier arguments as history. Add new topics to the [file guide](docs/file_guide.md). Keep one current bounds table.
