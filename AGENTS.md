# Working on the Presburger Lean repository

Use Lean 4.36.0 for the official formalization of Yu Tong’s essay and Ann Yasuhara’s method. Apply these conventions to proofs, audit scripts, and verification documentation. Start with the public theorem statements and the dated verification record. [PresburgerEssayTheorems.lean](PresburgerEssayTheorems.lean) · [README.md](README.md)

## Identify the mathematical claim

- The four public targets are `YuTong.Presburger.Essay.theorem1` through `YuTong.Presburger.Essay.theorem4`. Trace the relevant import and edit the proof at its point of construction. Preserve the target’s type, quantifier order, and hypotheses.
- The second target uses `historical_truth_primitive_recursive` from the Yasuhara development. Preserve its witness and the connection to `TrueSentenceCode`. The alternative semantic eliminator in `Presburger.lean` and the completeness theorem for the formal calculus serve distinct purposes. [YasuharaCompletion.lean](YasuharaCompletion.lean) · [PsCompleteness.lean](PsCompleteness.lean)
- For Theorems 3 and 4, keep the concrete `TapeMachine.model`, original sentence encoding, and definitions of time and peak workspace. In Theorem 3 the positive constant precedes the universal quantifier over deciders. In `sentence_space`, correctness and the space bound concern one run of the constructed decider.
- When a historical formula and a Lean lemma differ, consult the transcription and source comparison. Preserve the transcription and document the mathematical correction beside the proof. [Essay transcription](https://github.com/harrytong/presburger_lean/blob/v1.0.0/source/presburgers_theorem.tex) · [Source comparison](YASUHARA_COMPARISON.md)

## Build and audit a change

1. Use the toolchain pinned by `lean-toolchain` and the dependencies locked by `lake-manifest.json`. The official build and audit share the version-neutral entry point `audit_presburger.py`.
2. While repairing a proof, build the affected module first and read its first error or warning. For the full verification, invoke the driver from the repository root.
3. Keep build artifacts local to each platform. Lake may reuse that checkout’s current objects. Run all foundation checkpoints, module declaration audits, the essay type and axiom checks, and Comparator on every full invocation. Each run writes fresh evidence under `audit_full/`.
4. Verify the four challenge and solution declarations in separate modules. The challenge uses four intentional `sorry` bodies. Keep admissions out of the solution. The allowlist is exactly `propext`, `Classical.choice`, and `Quot.sound`. Use Lean’s default kernel and retain the independent reference statements. If a statement or one of its trusted definitions changes intentionally, identify the mathematical change and record the new reference revision.
5. Run Windows Comparator with `--inadvisably-no-sandbox` and record that setting. Use Comparator’s sandbox on Ubuntu. Report a verdict for the platform that produced it after the command exits successfully.

**Windows CMD**

```cmd
py audit_presburger.py
```

**Ubuntu**

```bash
python3 audit_presburger.py
```

## Publication and handoff

Publish the Lean sources, toolchain and dependency lock, challenge, Comparator configuration, and audit driver together. For an independent replay, use a fresh checkout of the published commit on the target machine. Record the commit alongside that machine’s result and logs. Changes to theorem statements, proof dependencies, or axiom policy require a fresh verification record.

In a maintainer handoff, describe what the current step established and any remaining steps. Provide Windows commands in copyable `cmd` blocks. When delivering project changes by chat, package the changed files in one verified ZIP with paths relative to the repository root.
