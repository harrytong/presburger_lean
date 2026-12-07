# Presburger’s theorem in Lean 4.36.0

This branch prepares Yu Tong’s four essay theorems for Palomar. The repository’s Lean and Python code is licensed under Apache-2.0. The [original publication](https://github.com/harrytong/presburger_lean/releases/tag/v1.0.0) contains the essay, historical scans and the audit of that release. The Palomar workflow checks the commit identified on its run page.

**This repository contains the official Lean 4.36.0 formalization of Yu Tong’s paper and Ann Yasuhara’s nine-step decision procedure.**

Can an algorithm decide whether a sentence about addition is true of the natural numbers? Presburger’s theorem says yes, even when the sentence quantifies over all natural numbers. This repository formalizes the decision procedure and two bounds on its computational cost.

The starting point is Yu Tong’s Rutgers essay, *Presburger’s Theorem: A Theory of Decidability of Addition on Natural Numbers*. Professor Ann Yasuhara assigned the topic and reviewed the essay. Its proof of decidability follows her *Recursive Function Theory and Logic* (1971), pp. 285–295. The repository preserves the transcription and gives the four numbered theorems a common Lean entry point. [Read the essay](https://github.com/harrytong/presburger_lean/blob/v1.0.0/source/presburgers_theorem.tex) · [Read the four Lean statements](PresburgerEssayTheorems.lean)

The formal language has zero, successor, addition, and equality. It excludes general multiplication of variables. The quantifier-elimination development uses order and congruence atoms in the extended quantifier-free language. Its truth checker connects finite token strings and numeric sentence codes to truth in the natural numbers.

The reference materials include the [original essay scan](https://github.com/harrytong/presburger_lean/blob/v1.0.0/source/Presburger_Original_Yu_Tong.pdf), the [PDF rendered from LaTeX](https://github.com/harrytong/presburger_lean/blob/v1.0.0/source/presburgers_theorem.pdf), and [six desktop captures of Yasuhara’s book, pp. 284–295](https://github.com/harrytong/presburger_lean/tree/v1.0.0/source/yasuhara_desktop).

## The four theorems

All four declarations are in the namespace `YuTong.Presburger.Essay`. Both complexity results use the same concrete tape-machine model. Here $n$ counts tokens in the encoding of the **original** sentence. [Machine model and cost definitions](PresburgerMachineModel.lean)

| Declaration | What it establishes |
| --- | --- |
| `theorem1` | For a closed elementary formula, the Boolean checker returns true exactly when the formula holds in the natural numbers. |
| `theorem2` | There is a primitive recursive Boolean function on natural numbers that accepts exactly the codes of true sentences. Its witness comes from the formalization of Yasuhara’s construction. |
| `theorem3` | There is a constant $c>0$ such that, for every correct tape decider and every sufficiently large $n$, some sentence of **exactly** length $n$ requires more than $2^{2^{cn}}$ steps. The threshold may depend on the decider. |
| `theorem4` | There is a correct tape decider with a doubly exponential workspace bound. The construction proves that for each encoded sentence, the same halting run gives the correct answer and uses at most $2^{2^{132n}}$ workspace. |

## Reading the proofs

- **Elementary formulas and quantifier elimination.** Start with `Elementary.check` and `theorem1_correct`. The same file contains an alternative semantic decision procedure built around `paperEliminator` and finite residue enumeration. [Presburger.lean](Presburger.lean)
- **The historical construction.** The second essay theorem uses `historical_truth_primitive_recursive`. Its proof supplies the checker, the proof of primitive recursiveness, and the equivalence with truth in the original language. The source comparison documents where displayed formulas require correction. [YasuharaCompletion.lean](YasuharaCompletion.lean) · [YASUHARA_COMPARISON.md](YASUHARA_COMPARISON.md)
- **Provability.** The formal calculus has a separate completeness development. For closed sentences it relates semantic truth to the existence of a derivation. [PsCompleteness.lean](PsCompleteness.lean)
- **Time and space.** The lower bound uses a diagonal argument for the tape model. The upper bound constructs a machine that validates its input, writes a marked representation, and runs the search. Its `sentence_space` theorem gives the explicit constant above. [PresburgerTheorem3.lean](PresburgerTheorem3.lean) · [PresburgerSearchTheorem4.lean](PresburgerSearchTheorem4.lean)

## Full build and audit

Use a source checkout on each machine. The toolchain pin is in `lean-toolchain`, and `lakefile.toml` pins mathlib by commit. On a fresh checkout, the driver lets Lake generate `lake-manifest.json` and checks all nine dependency revisions against the recorded build. [Dependency revisions](dependency-revisions.json) Install Git, Elan and Python 3.10 or later. On Ubuntu, the sandboxed Comparator also requires working `bubblewrap` (`bwrap`) and user namespaces. Keep the Lake build directory local to that checkout. On an empty checkout, the following optional command fetches the pinned dependency cache:

```sh
lake exe cache get
```

Run the same driver from the repository root on either platform. [Full build and audit script](audit_presburger.py)

**Windows CMD**

```cmd
py audit_presburger.py
```

**Ubuntu**

```bash
python3 audit_presburger.py
```

Lake builds the project’s proof modules and the two essay modules, reusing up-to-date compiled objects in the local checkout. The driver runs the foundation checks, all individual checkpoints, and the axiom audit for declarations in each proof module. It then checks the exact types and axiom dependencies of the four essay theorems. Comparator builds and exports the challenge and solution separately, compares the four statements, checks the permitted axioms, and runs Lean’s default kernel. [Challenge statements](PresburgerEssayChallenge.lean) · [Comparator configuration](presburger_comparator.json)

Each invocation creates a dated directory under `audit_full/` containing its own `result.json` and logs. The JSON records the platform, compiler version, source hashes, module inventory, sandbox mode, and verdict. The driver accepts a run only after every stage succeeds on that machine. Optional `*Cases.lean` simulations are outside the proof audit.

## Container build and audit

Docker Compose builds the pinned Lean toolchain and runs the full audit in one Ubuntu container. The container runs Comparator once on the four essay statements. Ubuntu and Docker Desktop for Windows (Linux containers) use the same Dockerfile and Compose service. Set `LEAN_NUM_THREADS` to suit the CPU cores available to Docker and the capacity you want to reserve for other work. The maintainer uses 24 on the Ubuntu server and 8 on the Windows workstation. Setup, commands, and instructions for collecting the logs are in the [container runbook](container/README.md).

## Verification of the original release

On December 7, 2026, the maintainer’s Windows checkout passed the four essay theorem type and axiom checks. Comparator accepted all four exported solution targets with Lean’s default kernel. The permitted axioms were `propext`, `Classical.choice`, and `Quot.sound`. Comparator ran with sandboxing disabled on Windows. The four `sorry` declarations in the challenge file are placeholders for the reference statements.

The Lean 4.36.0 formalization passed the full build and axiom audit on Ubuntu. Sandboxed Comparator accepted the four essay theorem statements and their exported proofs. The run recorded hashes for the audited inputs. [Ubuntu verification record](https://github.com/harrytong/presburger_lean/blob/v1.0.0/verification/ubuntu/result.json) · [Comparator configuration](https://github.com/harrytong/presburger_lean/blob/v1.0.0/verification/ubuntu/comparator.json) · [Comparator log](https://github.com/harrytong/presburger_lean/blob/v1.0.0/verification/ubuntu/comparator.log)
