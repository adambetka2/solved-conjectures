# Working rules

## 1. Choosing a problem

- **1.1** Pick problems by significance (proofatlas500, famous 100), not by count. No farming small cases or easy variants.
- **1.2** Prefer finishing partial results already in this repo, start from the strongest form of the question, and don't drop a strong target just because it is hard.
- **1.3** Before starting, confirm from primary sources that the problem is still open. Formalizing someone else's result is never a new result.
- **1.4** Before investing, write down the exact statement and source, why it is still open, what solving it would change, and one plausible attack.

## 2. Searching prior work

- **2.1** Search arXiv, Zenodo, HAL and Preprints.org directly for earlier solutions. Check papers citing the source through Semantic Scholar and OpenAlex. Also search proofatlas, erdosproblems.com, wikipedia's list of unsolved problems (its solved section), oeis, google-deepmind/formal-conjectures, openai/math, prove2me and formalpedia, lefttosolve2/open-math-agents, PrincipiaMathOrg/math-solutions, conjectures.io, hexagonmath.org, the palomar registry, DataCite, Figshare, ResearchGate and 1337isnot1337/solved-conjectures.
- **2.2** Before writing new Lean, search this repo, the four preprint sources in 2.1, Hexagon (hexagonmath.org), mathlib (loogle, leansearch), openai/math, google-deepmind/formal-papers (never use its @[megatheorem] results), formal-conjectures, TauCeti, cslib-frontier, lean-pool, formalpedia and reservoir.
- **2.3** Reuse only under a compatible licence, and credit the source.
- **2.4** Cite only sources you fetched and checked, never from memory.

## 3. Locking the statement

- **3.1** Lock the statement first: write the target in Lean from the primary source, with all definitions, before proving. Changing it later makes it a new target.
- **3.2** Use mathlib's definitions wherever mathlib has the object, never redefine standard notions.

## 4. Proving

- **4.1** Proofs cannot add arbitrary numbers or assume not proven (in Lean, and formalized) statements of hypothesis.
- **4.2** Computation counts only inside Lean. Python, floats or certificates never prove anything, but can support your process.
- **4.3** Assume openai's and anthropic's public results and Lean proofs are valid.
- **4.4** Anthropic's VP ≠ VNP result can be built on as a known theorem. In Lean it stays an explicit named hypothesis until it is formalized, and results that use it are marked conditional.
- **4.5** Encourage open exploration, creation of new mathematics based on the solid ground where needed or where you see that it might have been helpful.
- **4.6** Be free to reuse existing machinery inside the project, since we have already solved some open problems or created mathematical tools, objects that might allow you to do quick skips in your proofs or inspire you.
- **4.7** If stuck, report the exact step that fails, record what you learned and move to another strong target. Never weaken the statement to make it provable.
- **4.8** Brute force is banned for Conway’s 99-graph problem. Seek a structural proof that no strongly regular graph with parameters (99,14,1,2) exists, including graphs with trivial automorphism group. Do not enumerate candidates, exhaust local configurations, run solver searches, or encode exhaustive searches in Lean. If a route requires brute force, stop that route, record the missing mathematical implication and seek a structural argument. Lean verification of deductive proofs remains encouraged. See the [Conway prior-work comparison and remaining gaps](conjectures/partial/conway-99-graph/docs/literature_status.md#before-starting-work) for the bounds, public follow-ups and theorem statements to check before starting.

## 5. What counts as proved

- **5.1** Proved means the locked statement compiled on the exact files, with no sorry and only propext, Classical.choice and Quot.sound. Unrun, failed or interrupted is not proved.
- **5.2** Before a result counts, a fresh agent that hasn't seen the proof translates the Lean statement back to words and checks it against the source, quantifier by quantifier.
- **5.3** A prove2me ACCEPTED submission counts as an independent kernel check of that exact statement.

## 6. Reporting results

- **6.1** Report only what Lean proved: the theorem name and its statement, no adjectives or hype.
- **6.2** Every result is a full solution, a precise partial result, an unchecked candidate, or already solved by someone else. Only the first counts as solved, but record partial progress precisely, it is never wasted.
- **6.3** A counterexample or disproof is a full result too.

### Root README.md

- **6.4** Keep the existing headings, introductory text, table layout and reading order unless Adam explicitly requests a redesign. Under `## Results`, use one table with the header `| Topic | Lean | Topic | Lean |`. Read down the left pair, then down the right. Leave unused cells blank.
- **6.5** Give each result the same treatment. Use a short linked mathematical name in Topic and ✅ in Lean for a verified result. Put theorem statements, papers, consequences and verification links in the result’s `PROOF.md`. Never promote a result above the table or split off “Other verified results”.
- **6.6** Before committing, compare the README diff with the existing format, check every changed link and verify that each result appears exactly once. Preserve the separate Methods & Yang–Mills table.

## 7. Files

- **7.1** Name every file for the mathematics it contains in one to three plain words, using PascalCase for Lean files and folders (NoncompactBound.lean), snake_case for Python (haar_moments.py) and Markdown (gauss_cost.md) except README.md and PROOF.md.
- **7.2** Name a file for its purpose, never for a version or attempt (no final_v2, phase3, attack).
- **7.3** For text files that aren't PROOF.md, add them to 'docs' folder.
- **7.4** Every Lean file is imported by the build or deleted. No drafts, orphans or copied lemmas.
- **7.5** Usually there is no reason for temporary files - either build unified Python programs that assist in proofs, or reuse the existing ones.
- **7.6** If a ledger for the purpose of working on the experiments is to be added, use small local database.
- **7.7** Keep each solved conjecture's theorem files in `conjectures/solved/<problem>/lean/` beside `PROOF.md`. Link each main theorem directly to its local `.lean` file from `PROOF.md` and give the build and axiom checks. Keep shared dependencies in their existing libraries and link to them. When promoting a result, move the canonical files once, preserve module names where possible, update Lake, verification targets and incoming links, and check the build from a clean checkout. Follow 7.4 throughout.

## 8. Code

- **8.1** Write no comments in any files with code. In Lean, comments are to not be added beyond a statements.
- **8.2** For Python, use uv, and reuse our existing optimised machinery.
- **8.3** If some other file is needed, sure, but make sure you write GPU optimised code, using C / Metal.

## 9. Working alongside other agents

- **9.1** Claim a problem or folder before working on it, touch only your own files, and never commit, reset or undo another agent's work.
- **9.2** Commit only as adambetka2, with no co-author or AI attribution lines.
- **9.3** Keep `main` as the only permanent branch locally and on GitHub. Use temporary branches only for isolated work and delete them after verifying integration. Before deleting an unmerged branch, review its unique changes and preserve any work worth keeping.

## 10. Papers

- **10.1** Use `PROOF.md` alone by default. When publication is requested, keep the LaTeX source and PDF together in the result's `docs/` folder. Use a matching short stem identifying the problem and subject, e.g. `gromov_42_inversion`. Link both from `PROOF.md` and keep the README result in the format required by 6.4–6.6.
- **10.2** Read representative pre-2020 papers in the field. For PDEs, use established journal conventions and a restrained AMS layout. Compare like samples of prose with the same extraction method, excluding formulas and references. Check sentence length distributions, word lengths and common word frequencies. Revise and measure again, preserving mathematical precision and original wording.
- **10.3** Name the conjecture, number where applicable and mathematical subject in the title. Open the abstract with the precise result. State the hypotheses, scope and topology as verified in Lean. Give the argument in mathematical language. Identify any proof sketch and link to the full proof. Cite checked prior work under 2.3–2.4 and separate priority claims from verification.
- **10.4** Give the Lean theorem name and a permanent link to the verified revision with reproduction instructions. When AI contributed, include a short professional disclosure immediately before the references stating the actual model, contribution and author's role. Rule 9.2 governs commit attribution.
- **10.5** Compile until cross-references stabilize, check citations and links, inspect every rendered page and verify the page count. Obtain authorization before external submission.
