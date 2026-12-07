# Comparison with Yasuhara's supplied book pages

Reviewed visually on 2026-11-14 from the user's eleven screenshots, printed
pages 285–295 of Ann Yasuhara, *Recursive Function Theory and Logic* (1971),
section 14.5. No OCR layer or external full-text copy was used. Screenshot
identities, page numbers and hashes are in [the screenshot inventory](https://github.com/harrytong/presburger_lean/blob/v1.0.0/source/YASUHARA_SCREENSHOTS.json).
The original screenshots remain separate user attachments, not altered images
or reconstructed book pages in this archive.

The initial comparison updated source documentation only. The subsequent
review in `REVIEW_2026-11-14.md` adds source statements, output-shape proof
scripts and audit fixes. Neither revision invokes Lean compilation, execution,
elaboration, or kernel checking.

## Conclusion from the source comparison

The screenshots directly support the essay's attribution: its definitions,
preliminary congruence results, and nine-step elimination sequence closely
follow the book. This is stronger evidence than the earlier bibliographic
identification. It does not establish that every displayed expression in the
essay is identical to the book, or that every Lean transformation is literal.

The missing implementation in the earlier Lean draft was a translation
limitation. The book itself explicitly describes the existential elimination
operation and its recursive use. The project name `ExistentialEliminator`
packages that operation; it is not a historical term from the book.

## Main results and preliminary lemmas

| Yasuhara | Tong's essay | Current Lean counterpart and scope |
| --- | --- | --- |
| p. 286, Theorem 14.11 | p. 3, Theorem 1 | `theorem1_decide`, `theorem1_correct`: elementary evaluator and correctness scripts. |
| p. 287, description of one existential removal and recursive repetition | pp. 2–3 and pp. 6–10 | `ExistentialEliminator`, generic `toQF`, and new concrete `paperEliminator`. |
| p. 287, Lemma 14.4 | p. 3, Lemma 1 | Quantifier congruence and `Context.preserves_equiv`. |
| p. 287, Lemma 14.5 | p. 4, Fact 1 | Formula-context replacement. The premise/occurrence mismatch noted below is visible in the book too. |
| p. 288, Exercise 14.22(a), (b), (c) | p. 4, Facts 2, 3, 4 | `fact2`, `fact3`, `fact4`; the last is currently formulated over integers. |
| p. 288, Exercise 14.22(d), (e) | pp. 4–5, Lemmas 2, 3 | `Lemma2Obligation` remains a statement; `lemma3` has an integer-domain proof script. |
| p. 288, Exercise 14.22(f), (g), (h), (i) | p. 5, Facts 5, 6, 7, 8 | Named obligation definitions and `fact6`. The new residue-enumeration implementation does not assume those obligations as proofs. |
| pp. 288–289, Exercise 14.22(j) | p. 5, congruence-system algorithm | Historical gcd/lcm route; finite residue enumeration is the documented implementation variant. |
| p. 293, Theorem 14.12 | p. 10, Theorem 2 | General decision construction and `paperCheckSentence_correct`, still uncompiled. |
| p. 293, Theorem 14.13 and Exercise 14.35 | No separate axiomatic-completeness theorem in the essay's main decision construction | Additional claim about provability in Ps. Not formalized by the present truth-decision procedure. |
| p. 294, corollary | Beyond the essay's principal standard-model decision claim | Decidability of the axiomatized theory, using the preceding completeness result. |

The book leaves several supporting results as exercises. Those exercises are
real formalization obligations: citing the book or recording an exercise's
statement is not a Lean proof of it. An alternative implementation can avoid
particular exercises only by supplying its own correctness chain, as the
current residue route attempts to do.

## Nine-step alignment

| Step | Book location | Essay location | Lean construction |
| --- | --- | --- | --- |
| 1: eliminate equality/negative literals and take DNF | p. 289; Exercises 14.23–14.24 | p. 6 | `atomDNF`, `toDNF`, `andDNF`, and final positive-output conversion. Congruence complements are delayed until output rather than immediately expanded. |
| 2: collect coefficients of x, cancel and split residues | pp. 289–290; Exercises 14.25–14.29 | p. 6 | `linearize`, `less`, `Guard.specialize`, `guardsAt`. |
| 3: congruence reduction and common inequality coefficients | pp. 290–291; Exercise 14.30 | p. 7 | `coefficientProduct`, `scaleBound`, `scaledBounds`, finite congruence-period enumeration. The book orders the congruence part before the inequality part; the essay presents the inequality part first. |
| 4: active minimum/maximum bound cases | p. 291; Exercises 14.31–14.32 | p. 7 | `lowerAnchors`, minimum-slack selection, all-upper-bound tests. This is a uniform implementation rather than the same intermediate disjunction. |
| 5: distribute the existential and separate independent parts | p. 291; Exercise 14.33 | pp. 7–8 | Clause/DNF semantics and retained guards. The code retains every independent conjunct as well as every bound. |
| 6: cases with missing constraints | p. 292; Exercise 14.34 | p. 8 | `solveBounds`, zero case and synthetic positive boundary. The uniform test replaces the book's separate case treatments. |
| 7: normalize the quantified coefficient | p. 292 | p. 9 | `scaledBounds_correct`, `congruence_scale`, `scaled_residue_witness`. The image/residue condition is represented explicitly. |
| 8: finite residue-window replacement | pp. 292–293 | pp. 9–10 | Earlier `step8_correct` for the displayed special form; `candidate_correct`, `finite_boundary_witness`, `solveBounds_correct` for the generalized implementation. |
| 9: DNF and equivalent substitution into the larger formula | p. 293 | p. 10 | `Paper.eliminate_correct`, `paperEliminator`, and the recursive correctness construction. |

The common method is now directly supported by the supplied primary source.
Equivalence of the implementation variants remains a matter for their own
Lean proofs and mathematical review; the screenshots do not by themselves
verify the alternative algorithm.

## Displayed expressions requiring explicit treatment

These observations are about the supplied images, not a claim that all editions
have identical printing or that an intended proof is invalid.

1. **Strict inequality abbreviation, p. 286.** The displayed existential uses
   s+x=t, also seen in the essay. In the present Lean interpretation, where
   naturals include zero, that formula expresses non-strict comparison. The
   corrected Lean bridge uses a successor. The book refers back to earlier
   definitions of its arithmetic structure; those earlier pages are not part
   of these screenshots. Do not infer the full earlier domain convention from
   this page alone.

2. **Replacement lemma, p. 287.** Lemma 14.5 mentions B as a subformula in one
   premise but replacement of an occurrence of A by B in the next. The essay
   follows that wording. The code's explicit context hole states which
   occurrence is being replaced, removing that ambiguity.

3. **Step 2(b), p. 289.** In the m>n branch the book visibly retains the term r
   in the replacement. The essay's corresponding display omits it. The
   project's normalized inequality retains both remainder terms. This is a
   concrete example where “same method” should not be strengthened to
   “every printed expression is identical.” Other details in that printed
   line should be read with its full arithmetic side conditions.

4. **Step 8, p. 292.** The finite disjunction runs to n in the book, whereas
   the essay's corresponding display uses q. Both supplied displays use
   s+j<t in the second branch. The current corrected normal-form lemma uses
   r+j<t, with the positivity and canonical-residue hypotheses stated. The
   earlier counterexample explains why that distinction matters under the
   Lean semantics. The book's screenshot confirms that this particular
   displayed expression was not introduced solely in the essay.

5. **Proof versus statement, pp. 292–293.** The accompanying residue argument
   is available for comparison now, but its exact indexing and bound variables
   should be assessed together with the display. The current generalized
   finite-boundary proof remains an explicitly different proof organization.

## What pages 294–295 add

After the Presburger decidability/completeness discussion, Exercise 14.36
introduces dense linear orders, and page 295 adds the no-endpoint condition
and requests a quantifier-elimination argument for that theory. This is an
additional example of the method; it supplies no extra step needed by the
Presburger eliminator. The supplied page 295 completes the requested source
range, rather than extending the nine-step construction.

The note on p. 285 also credits Presburger's original work and notes by Mitsuru
Yasuhara based on Hilbert–Bernays. This adds detail to the historical provenance;
the essay correctly identifies Ann Yasuhara's book as its immediate exposition.

## Effect on the current project

- The earlier “book pages unavailable” limitation is resolved for pp. 285–295.
- Exercise and theorem numbers can now be traced directly to the screenshots.
- The existing implementation variations remain documented variations.
- No source proof, algorithm, mathematical transcription, or Lean run status
  was changed merely on the basis of the initial comparison. Subsequent
  changes and additional findings are recorded in `REVIEW_2026-11-14.md`.
- Axiomatic completeness, the machine-encoding bridge, and complexity proofs
  remain separate from the current standard-model decision construction.
