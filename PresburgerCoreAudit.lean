module

public import DecidabilityCapstone
public import PsPackingFullAdders

/-! Endpoints for the historical correspondence and final cost checkpoint. -/

@[expose] public section

set_option pp.explicit true

-- Presburger.lean
#check YuTong.Presburger.theorem1_correct
#print axioms YuTong.Presburger.theorem1_correct
#check YuTong.Presburger.paperCheckSentence_correct
#print axioms YuTong.Presburger.paperCheckSentence_correct
#check YuTong.Presburger.paperElementary_shape
#print axioms YuTong.Presburger.paperElementary_shape
#check YuTong.Presburger.Printed.strictLess_counterexample
#print axioms YuTong.Presburger.Printed.strictLess_counterexample
#check YuTong.Presburger.Complexity.Prodn_counterexample
#print axioms YuTong.Presburger.Complexity.Prodn_counterexample

-- DecidabilityCapstone.lean
#check YuTong.Presburger.ComputabilityFoundation.DecidabilityCapstone.presburger_semantic_decidability
#print axioms YuTong.Presburger.ComputabilityFoundation.DecidabilityCapstone.presburger_semantic_decidability
#check YuTong.Presburger.ComputabilityFoundation.DecidabilityCapstone.malformed_number_rejected
#print axioms YuTong.Presburger.ComputabilityFoundation.DecidabilityCapstone.malformed_number_rejected

-- OriginalLanguage.lean
#check YuTong.Presburger.Original.less_correct
#print axioms YuTong.Presburger.Original.less_correct

-- YasuharaPreprocessing.lean
#check YuTong.Presburger.Yasuhara.Preprocessing.prenex_correct
#print axioms YuTong.Presburger.Yasuhara.Preprocessing.prenex_correct
#check YuTong.Presburger.Yasuhara.Preprocessing.existentialNormalForm_correct
#print axioms YuTong.Presburger.Yasuhara.Preprocessing.existentialNormalForm_correct
#check YuTong.Presburger.Yasuhara.Preprocessing.preprocess_correct
#print axioms YuTong.Presburger.Yasuhara.Preprocessing.preprocess_correct
#check YuTong.Presburger.Yasuhara.Preprocessing.checkOriginal_correct
#print axioms YuTong.Presburger.Yasuhara.Preprocessing.checkOriginal_correct

-- YasuharaStep1.lean
#check YuTong.Presburger.Yasuhara.step1_correct
#print axioms YuTong.Presburger.Yasuhara.step1_correct
#check YuTong.Presburger.Yasuhara.printed_step1_endpoint_counterexample
#print axioms YuTong.Presburger.Yasuhara.printed_step1_endpoint_counterexample

-- YasuharaStep2.lean
#check YuTong.Presburger.Yasuhara.Step2.step2_correct
#print axioms YuTong.Presburger.Yasuhara.Step2.step2_correct
#check YuTong.Presburger.Yasuhara.Step2.dropped_right_residual_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step2.dropped_right_residual_counterexample

-- YasuharaStep3.lean
#check YuTong.Presburger.Yasuhara.Step3.step3_correct
#print axioms YuTong.Presburger.Yasuhara.Step3.step3_correct

-- YasuharaStep4.lean
#check YuTong.Presburger.Yasuhara.Step4.step4_correct
#print axioms YuTong.Presburger.Yasuhara.Step4.step4_correct
#check YuTong.Presburger.Yasuhara.Step4.printed_upper_direction_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step4.printed_upper_direction_counterexample

-- YasuharaStep5.lean
#check YuTong.Presburger.Yasuhara.Step5.step5_correct
#print axioms YuTong.Presburger.Yasuhara.Step5.step5_correct
#check YuTong.Presburger.Yasuhara.Step5.guard_mixing_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step5.guard_mixing_counterexample

-- YasuharaStep6.lean
#check YuTong.Presburger.Yasuhara.Step6.step6_correct
#print axioms YuTong.Presburger.Yasuhara.Step6.step6_correct
#check YuTong.Presburger.Yasuhara.Step6.image_condition_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step6.image_condition_counterexample

-- YasuharaStep7.lean
#check YuTong.Presburger.Yasuhara.Step7.step7_correct
#print axioms YuTong.Presburger.Yasuhara.Step7.step7_correct
#check YuTong.Presburger.Yasuhara.Step7.image_restriction_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step7.image_restriction_counterexample

-- YasuharaStep8.lean
#check YuTong.Presburger.Yasuhara.Step8.step8_correct
#print axioms YuTong.Presburger.Yasuhara.Step8.step8_correct
#check YuTong.Presburger.Yasuhara.Step8.printed_upper_counterexample
#print axioms YuTong.Presburger.Yasuhara.Step8.printed_upper_counterexample
#check YuTong.Presburger.Yasuhara.Step8.bounded_residue_needed
#print axioms YuTong.Presburger.Yasuhara.Step8.bounded_residue_needed

-- YasuharaStep9.lean
#check YuTong.Presburger.Yasuhara.Step9.firstNine_correct
#print axioms YuTong.Presburger.Yasuhara.Step9.firstNine_correct
#check YuTong.Presburger.Yasuhara.Step9.replace_correct
#print axioms YuTong.Presburger.Yasuhara.Step9.replace_correct

-- YasuharaIteration.lean
#check YuTong.Presburger.Yasuhara.Iteration.next_decreases
#print axioms YuTong.Presburger.Yasuhara.Iteration.next_decreases
#check YuTong.Presburger.Yasuhara.Iteration.passCount_eq
#print axioms YuTong.Presburger.Yasuhara.Iteration.passCount_eq
#check YuTong.Presburger.Yasuhara.Iteration.eliminate_correct
#print axioms YuTong.Presburger.Yasuhara.Iteration.eliminate_correct

-- YasuharaCompletion.lean
#check YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.eliminate_primrec
#print axioms YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.eliminate_primrec
#check YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_primrec
#print axioms YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_primrec
#check YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_semantics
#print axioms YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_semantics
#check YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_reject
#print axioms YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion.originalNumber_reject

-- PsNormalizationDerivations.lean
#check YuTong.Presburger.PsDerivations.step1_derivation
#print axioms YuTong.Presburger.PsDerivations.step1_derivation
#check YuTong.Presburger.PsDerivations.steps12_derivation
#print axioms YuTong.Presburger.PsDerivations.steps12_derivation

-- PsStep3Derivations.lean
#check YuTong.Presburger.PsDerivations.Third.firstThree
#print axioms YuTong.Presburger.PsDerivations.Third.firstThree

-- PsBoundsAndGuards.lean
#check YuTong.Presburger.PsDerivations.Fourth.firstFour
#print axioms YuTong.Presburger.PsDerivations.Fourth.firstFour
#check YuTong.Presburger.PsDerivations.Fifth.firstFive
#print axioms YuTong.Presburger.PsDerivations.Fifth.firstFive

-- PsStep6Derivations.lean
#check YuTong.Presburger.PsDerivations.Sixth.firstSix
#print axioms YuTong.Presburger.PsDerivations.Sixth.firstSix

-- PsStep7Derivations.lean
#check YuTong.Presburger.PsDerivations.Seventh.firstSeven
#print axioms YuTong.Presburger.PsDerivations.Seventh.firstSeven

-- PsStep8Derivations.lean
#check YuTong.Presburger.PsDerivations.Eighth.firstEight
#print axioms YuTong.Presburger.PsDerivations.Eighth.firstEight
#check YuTong.Presburger.PsDerivations.Eighth.firstNine
#print axioms YuTong.Presburger.PsDerivations.Eighth.firstNine
#check YuTong.Presburger.PsDerivations.Driver.onePass
#print axioms YuTong.Presburger.PsDerivations.Driver.onePass
#check YuTong.Presburger.PsDerivations.Driver.finishProof
#print axioms YuTong.Presburger.PsDerivations.Driver.finishProof
#check YuTong.Presburger.PsDerivations.Historical.historicalCertificate
#print axioms YuTong.Presburger.PsDerivations.Historical.historicalCertificate
#check YuTong.Presburger.PsDerivations.Historical.originalHistorical
#print axioms YuTong.Presburger.PsDerivations.Historical.originalHistorical

-- PsCompleteness.lean
#check YuTong.Presburger.PsDerivations.Completeness.sentence_iff
#print axioms YuTong.Presburger.PsDerivations.Completeness.sentence_iff
#check YuTong.Presburger.PsDerivations.Completeness.sentence_dichotomy
#print axioms YuTong.Presburger.PsDerivations.Completeness.sentence_dichotomy
#check YuTong.Presburger.PsDerivations.Completeness.provable_iff_valid
#print axioms YuTong.Presburger.PsDerivations.Completeness.provable_iff_valid
#check YuTong.Presburger.PsDerivations.Completeness.certificate_iff_valid
#print axioms YuTong.Presburger.PsDerivations.Completeness.certificate_iff_valid
#check YuTong.Presburger.PsDerivations.Completeness.historical_check_iff_provable
#print axioms YuTong.Presburger.PsDerivations.Completeness.historical_check_iff_provable
#check YuTong.Presburger.PsDerivations.Completeness.provable_codes_primrec
#print axioms YuTong.Presburger.PsDerivations.Completeness.provable_codes_primrec

-- YasuharaComplexity.lean
#check YuTong.Presburger.Yasuhara.Complexity.historical_output_bound
#print axioms YuTong.Presburger.Yasuhara.Complexity.historical_output_bound

-- PsCertificateBounds.lean
#check YuTong.Presburger.PsCertificates.Bounds.bits_computable
#print axioms YuTong.Presburger.PsCertificates.Bounds.bits_computable
#check YuTong.Presburger.PsCertificates.Bounds.bits_spec
#print axioms YuTong.Presburger.PsCertificates.Bounds.bits_spec
#check YuTong.Presburger.PsCertificates.Bounds.bits_min
#print axioms YuTong.Presburger.PsCertificates.Bounds.bits_min

-- PsPackingFullAdders.lean
#check YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.multiply_spec
#print axioms YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.multiply_spec
#check YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.certificate_adders_le
#print axioms YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.certificate_adders_le
#check YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.accepted_counts
#print axioms YuTong.Presburger.PsCertificates.ExpansionCosts.GraphChecker.Costs.InputBounds.Polynomial.Dense.Payload.Construction.Formulas.Prefix.Packing.Schoolbook.Serial.accepted_counts
