module

public import YasuharaUniformStep6
public import YasuharaStep7Computability

/-!
Uniform Step 7: ordered admissible-residue refinement retains the multiplication image.
The previous output encoding and all original branch data are preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep7

structure Core where
  modulus : ℕ
  modulus_pos : 0 < modulus
  residue : ℕ
  residue_lt : residue < modulus
  residual : TermTokens
  upper : TermTokens
  lower : TermTokens

structure Branch where
  guards : List YasuharaUniformLiterals.PositiveCode
  core : Core

structure Output where
  pending : List Branch
  independent : YasuharaUniformLiterals.DNFCode

def factor (c : YasuharaUniformStep6.Core) : ℕ := c.congruence.coefficient * c.coefficient

theorem factor_pos (c : YasuharaUniformStep6.Core) : 0 < factor c :=
  Nat.mul_pos c.congruence.coefficient_pos c.positive

def period (c : YasuharaUniformStep6.Core) : ℕ := factor c * c.congruence.modulus

theorem period_pos (c : YasuharaUniformStep6.Core) : 0 < period c :=
  Nat.mul_pos (factor_pos c) c.congruence.modulus_pos

/-- Total on every numeric index; refinement uses only indices below the modulus. -/
def candidateData (c : YasuharaUniformStep6.Core) (i : ℕ) : Core :=
  ⟨period c,period_pos c,factor c * (i % c.congruence.modulus),
    (mul_lt_mul_iff_of_pos_left (factor_pos c)).mpr (Nat.mod_lt i c.congruence.modulus_pos),
    YasuharaUniformStep2.scaleCode c.congruence.coefficient c.residual,
    YasuharaUniformStep2.scaleCode c.congruence.coefficient c.upper,
    YasuharaUniformStep2.scaleCode c.congruence.coefficient c.lower⟩

abbrev CoreRaw := PositiveCoefficient × ℕ × TermTokens × TermTokens × TermTokens

def CoreValid (p : CoreRaw ) : Prop := p.2.1 < p.1.val

instance coreValidDecidable (p : CoreRaw ) : Decidable (CoreValid p) :=
  inferInstanceAs (Decidable (p.2.1 < p.1.val))

theorem coreValid_primrec : PrimrecPred (@CoreValid ) :=
  Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
    (positiveCoefficient_value_primrec.comp Primrec.fst)

abbrev CoreFields := {p : CoreRaw  // CoreValid p}

instance coreFieldsPrimcodable : Primcodable (CoreFields ) :=
  Primcodable.subtype (coreValid_primrec )

def coreEquiv : Core  ≃ CoreFields  where
  toFun c := ⟨(⟨c.modulus, c.modulus_pos⟩, c.residue, c.residual, c.upper, c.lower), c.residue_lt⟩
  invFun p := ⟨p.val.1.val, p.val.1.property, p.val.2.1, p.property,
    p.val.2.2.1, p.val.2.2.2.1, p.val.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨⟨N, hN⟩, m, r, u, l⟩, hm⟩; rfl

instance corePrimcodable : Primcodable (Core ) :=
  Primcodable.ofEquiv (CoreFields ) (coreEquiv )

theorem core_fields_primrec : Primrec (coreEquiv ) := Primrec.of_equiv

theorem core_fromFields_primrec : Primrec (coreEquiv ).symm := Primrec.of_equiv_symm

theorem core_raw_primrec : Primrec (fun c : Core  => (coreEquiv  c).val) :=
  Primrec.subtype_val.comp (core_fields_primrec )

theorem input_coefficient_primrec : Primrec (@YasuharaUniformStep6.Core.coefficient ) :=
  positiveCoefficient_value_primrec.comp (Primrec.fst.comp (YasuharaUniformStep6.core_fields_primrec ))

theorem input_residual_primrec : Primrec (@YasuharaUniformStep6.Core.residual ) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaUniformStep6.core_fields_primrec ))

theorem input_upper_primrec : Primrec (@YasuharaUniformStep6.Core.upper ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep6.core_fields_primrec )))

theorem input_lower_primrec : Primrec (@YasuharaUniformStep6.Core.lower ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep6.core_fields_primrec ))))

theorem input_congruence_primrec : Primrec (@YasuharaUniformStep6.Core.congruence ) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (YasuharaUniformStep6.core_fields_primrec ))))

theorem input_k_primrec : Primrec (fun c : YasuharaUniformStep6.Core => c.congruence.coefficient) :=
  YasuharaCongruence.coefficient_primrec.comp (input_congruence_primrec )

theorem input_modulus_primrec : Primrec (fun c : YasuharaUniformStep6.Core => c.congruence.modulus) :=
  YasuharaCongruence.modulus_primrec.comp (input_congruence_primrec )

theorem input_residue_primrec : Primrec (fun c : YasuharaUniformStep6.Core => c.congruence.residue) :=
  YasuharaCongruence.residue_primrec.comp (input_congruence_primrec )

theorem factor_primrec : Primrec (@factor ) :=
  Primrec.nat_mul.comp (input_k_primrec ) (input_coefficient_primrec )

theorem period_primrec : Primrec (@period ) :=
  Primrec.nat_mul.comp (factor_primrec ) (input_modulus_primrec )

theorem positive_period_primrec :
    Primrec (fun c : YasuharaUniformStep6.Core => (⟨period c, period_pos c⟩ : PositiveCoefficient)) := by
  apply Primrec.subtype_val_iff.mp
  exact period_primrec 

theorem candidateData_primrec : Primrec₂ (candidateData ) := by
  have hp : Primrec (fun p : YasuharaUniformStep6.Core × ℕ =>
      (coreEquiv  (candidateData  p.1 p.2)).val) :=
    ((positive_period_primrec ).comp Primrec.fst).pair
      ((Primrec.nat_mul.comp ((factor_primrec ).comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd ((input_modulus_primrec ).comp Primrec.fst))).pair
        (((YasuharaUniformStep2.scaleCode_primrec).comp ((input_k_primrec ).comp Primrec.fst) ((input_residual_primrec ).comp Primrec.fst)).pair
          (((YasuharaUniformStep2.scaleCode_primrec).comp ((input_k_primrec ).comp Primrec.fst) ((input_upper_primrec ).comp Primrec.fst)).pair
            ((YasuharaUniformStep2.scaleCode_primrec).comp ((input_k_primrec ).comp Primrec.fst) ((input_lower_primrec ).comp Primrec.fst)))))
  have hs : Primrec (fun p : YasuharaUniformStep6.Core × ℕ => coreEquiv  (candidateData  p.1 p.2)) :=
    Primrec.subtype_val_iff.mp hp
  exact (core_fromFields_primrec ).comp hs

/-- Re-express filtering as a first-order right fold, retaining exact order. -/
def residueFold (c : YasuharaUniformStep6.Core) (xs : List ℕ) : List ℕ :=
  xs.foldr (fun i tail => if Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue
    then i :: tail else tail) []

theorem residueFold_eq (c : YasuharaUniformStep6.Core) (xs : List ℕ) :
    residueFold  c xs = xs.filter (fun i => decide (Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : Cong c.congruence.modulus (c.congruence.coefficient * i) c.congruence.residue <;>
      simp [residueFold, h] at ih ⊢ <;> exact ih

theorem residueFold_primrec : Primrec₂ (residueFold ) := by
  have hc : PrimrecPred (fun p : (YasuharaUniformStep6.Core × List ℕ) × (ℕ × List ℕ) =>
      Cong p.1.1.congruence.modulus (p.1.1.congruence.coefficient * p.2.1) p.1.1.congruence.residue) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_mul.comp ((input_k_primrec ).comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
        ((input_modulus_primrec ).comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_mod.comp ((input_residue_primrec ).comp (Primrec.fst.comp Primrec.fst))
        ((input_modulus_primrec ).comp (Primrec.fst.comp Primrec.fst)))
  have hs : Primrec₂ (fun (p : YasuharaUniformStep6.Core × List ℕ) (r : ℕ × List ℕ) =>
      if Cong p.1.congruence.modulus (p.1.congruence.coefficient * r.1) p.1.congruence.residue
      then r.1 :: r.2 else r.2) :=
    Primrec.ite hc (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const ([] : List ℕ)) hs

def residueValues (c : YasuharaUniformStep6.Core) : List ℕ :=
  residueFold  c (List.range c.congruence.modulus)

theorem residueValues_primrec : Primrec (residueValues ) :=
  (residueFold_primrec ).comp Primrec.id (Primrec.list_range.comp (input_modulus_primrec ))

def normalizeCore (c : YasuharaUniformStep6.Core) : List (Core ) :=
  (residueValues  c).map (candidateData  c)

theorem normalizeCore_primrec : Primrec (normalizeCore ) :=
  Primrec.list_map (residueValues_primrec ) (candidateData_primrec )

abbrev BranchFields := List YasuharaUniformLiterals.PositiveCode × Core 

def branchEquiv : Branch  ≃ BranchFields  where
  toFun b := (b.guards, b.core)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

instance branchPrimcodable : Primcodable (Branch ) :=
  Primcodable.ofEquiv (BranchFields ) (branchEquiv )

theorem branch_fields_primrec : Primrec (branchEquiv ) := Primrec.of_equiv

theorem branch_fromFields_primrec : Primrec (branchEquiv ).symm := Primrec.of_equiv_symm

abbrev OutputFields := List (Branch ) × YasuharaUniformLiterals.DNFCode

def outputEquiv : Output  ≃ OutputFields  where
  toFun o := (o.pending, o.independent)
  invFun p := ⟨p.1, p.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by cases p; rfl

instance outputPrimcodable : Primcodable (Output ) :=
  Primcodable.ofEquiv (OutputFields ) (outputEquiv )

theorem output_fields_primrec : Primrec (outputEquiv ) := Primrec.of_equiv

theorem output_fromFields_primrec : Primrec (outputEquiv ).symm := Primrec.of_equiv_symm

def processBranch (b : YasuharaUniformStep6.Branch) : List Branch :=
  (normalizeCore b.core).map (fun c => ⟨b.guards,c⟩)

def step7 (o : YasuharaUniformStep6.Output) : Output :=
  ⟨o.pending.flatMap processBranch,o.independent⟩

theorem processBranch_primrec : Primrec (@processBranch ) := by
  have hc : Primrec (fun b : YasuharaUniformStep6.Branch => b.core) := Primrec.snd.comp (YasuharaUniformStep6.branch_fields_primrec )
  have hg : Primrec (fun b : YasuharaUniformStep6.Branch => b.guards) := Primrec.fst.comp (YasuharaUniformStep6.branch_fields_primrec )
  have hs : Primrec₂ (fun (b : YasuharaUniformStep6.Branch) (c : Core ) => (⟨b.guards, c⟩ : Branch )) :=
    (branch_fromFields_primrec ).comp ((hg.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_map ((normalizeCore_primrec ).comp hc) hs

theorem step7_primrec : Primrec (@step7 ) := by
  have hb : Primrec₂ (fun (_ : YasuharaUniformStep6.Output) (b : YasuharaUniformStep6.Branch) => processBranch b) :=
    (processBranch_primrec ).comp Primrec.snd
  have hp := (YasuharaStep4Computability.flatMap_primrec _ hb).comp Primrec.id (YasuharaUniformStep6.output_pending_primrec )
  exact (output_fromFields_primrec ).comp (hp.pair (YasuharaUniformStep6.output_independent_primrec ))


def coreCode {n : ℕ} (c : Yasuhara.Step7.Core n) : Core :=
  ⟨c.modulus,c.modulus_pos,c.residue,c.residue_lt,Encoding.encodeTerm c.residual,
    Encoding.encodeTerm c.upper,Encoding.encodeTerm c.lower⟩

def branchCode {n : ℕ} (b : Yasuhara.Step7.Branch n) : Branch :=
  ⟨b.guards.map YasuharaUniformLiterals.positiveCode,coreCode b.core⟩

def outputCode {n : ℕ} (o : Yasuhara.Step7.Output n) : Output :=
  ⟨o.pending.map branchCode,YasuharaUniformLiterals.dnfCode o.independent⟩

theorem coreCode_encode {n : ℕ} (c : Yasuhara.Step7.Core n) :
    Encodable.encode (coreCode c) = Encodable.encode c := rfl

theorem branchCode_encode {n : ℕ} (b : Yasuhara.Step7.Branch n) :
    Encodable.encode (branchCode b) = Encodable.encode b := by
  change Nat.pair (Encodable.encode (b.guards.map YasuharaUniformLiterals.positiveCode))
    (Encodable.encode (coreCode b.core)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,coreCode_encode]
  rfl

theorem outputCode_encode {n : ℕ} (o : Yasuhara.Step7.Output n) :
    Encodable.encode (outputCode o) = YasuharaStep7Computability.packOutput o := by
  change Nat.pair (Encodable.encode (o.pending.map branchCode))
    (Encodable.encode (YasuharaUniformLiterals.dnfCode o.independent)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ branchCode_encode,YasuharaUniformLiterals.dnfCode_encode]
  rfl

theorem factor_exact {n : ℕ} (c : Yasuhara.Step6.Core n) :
    factor (YasuharaUniformStep6.coreCode c) = Yasuhara.Step7.factor c := rfl

theorem period_exact {n : ℕ} (c : Yasuhara.Step6.Core n) :
    period (YasuharaUniformStep6.coreCode c) = Yasuhara.Step7.period c := rfl

theorem candidateData_exact {n : ℕ} (c : Yasuhara.Step6.Core n) (i : ℕ) :
    candidateData (YasuharaUniformStep6.coreCode c) i =
      coreCode (YasuharaStep7Computability.candidateData n c i) := by
  simp only [candidateData,YasuharaStep7Computability.candidateData,Yasuhara.Step7.candidate,
    coreCode,YasuharaUniformStep6.coreCode,factor,period,Yasuhara.Step7.factor,Yasuhara.Step7.period,
    YasuharaUniformStep2.scaleCode_encode]

theorem candidateData_fin {n : ℕ} (c : Yasuhara.Step6.Core n) (i : Fin c.congruence.modulus) :
    candidateData (YasuharaUniformStep6.coreCode c) i.val = coreCode (Yasuhara.Step7.candidate c i) := by
  rw [candidateData_exact,YasuharaStep7Computability.candidateData_fin]

theorem candidateData_bounded (c : YasuharaUniformStep6.Core) (i : ℕ) :
    (candidateData c i).residue < (candidateData c i).modulus := (candidateData c i).residue_lt

theorem residueValues_exact {n : ℕ} (c : Yasuhara.Step6.Core n) :
    residueValues (YasuharaUniformStep6.coreCode c) = YasuharaStep7Computability.residueValues n c := rfl

theorem residueValues_fin {n : ℕ} (c : Yasuhara.Step6.Core n) :
    residueValues (YasuharaUniformStep6.coreCode c) = (Yasuhara.Step7.residues c).map Fin.val := by
  rw [residueValues_exact,YasuharaStep7Computability.residueValues_eq]

theorem normalizeCore_exact {n : ℕ} (c : Yasuhara.Step6.Core n) :
    normalizeCore (YasuharaUniformStep6.coreCode c) = (Yasuhara.Step7.normalizeCore c).map coreCode := by
  rw [← YasuharaStep7Computability.normalizeData_eq n c]
  simp only [normalizeCore,YasuharaStep7Computability.normalizeData,residueValues_exact,
    List.map_map,Function.comp_def]
  exact congrArg (fun f : ℕ → Core => (YasuharaStep7Computability.residueValues n c).map f)
    (funext (candidateData_exact c))

theorem processBranch_exact {n : ℕ} (b : Yasuhara.Step6.Branch n) :
    processBranch (YasuharaUniformStep6.branchCode b) =
      (Yasuhara.Step7.processBranch b).map branchCode := by
  simp only [processBranch,YasuharaUniformStep6.branchCode,normalizeCore_exact,
    Yasuhara.Step7.processBranch,List.map_map,Function.comp_def,branchCode]

theorem step7_exact {n : ℕ} (o : Yasuhara.Step6.Output n) :
    step7 (YasuharaUniformStep6.outputCode o) = outputCode (Yasuhara.Step7.step7 o) := by
  simp only [step7,YasuharaUniformStep6.outputCode,outputCode,Yasuhara.Step7.step7,
    List.flatMap_map,List.map_flatMap,processBranch_exact]

/-- Every term is validated before admissible-residue filtering. -/
def validateCore (n : ℕ) (c : YasuharaUniformStep6.Core) : Option YasuharaUniformStep6.Core :=
  (YasuharaUniformStep4.both (termCanonicalDecodeTokens n c.residual)
    (YasuharaUniformStep4.both (termCanonicalDecodeTokens n c.upper)
      (termCanonicalDecodeTokens n c.lower))).map
    (fun p => ⟨c.coefficient,c.positive,p.1,p.2.1,p.2.2,c.congruence⟩)

def restoreCore (n : ℕ) (c : YasuharaUniformStep6.Core) : Option (Yasuhara.Step6.Core n) :=
  (YasuharaUniformStep4.both (decodeTerm n c.residual)
    (YasuharaUniformStep4.both (decodeTerm n c.upper) (decodeTerm n c.lower))).map
    (fun p => ⟨c.coefficient,c.positive,p.1,p.2.1,p.2.2,c.congruence⟩)

theorem validateCore_primrec : Primrec₂ validateCore := by
  have hr := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_residual_primrec.comp Primrec.snd)
  have hu := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_upper_primrec.comp Primrec.snd)
  have hl := termCanonicalDecodeTokens_primrec.comp Primrec.fst (input_lower_primrec.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : ℕ × YasuharaUniformStep6.Core)
      (r : TermTokens × TermTokens × TermTokens) =>
      (⟨p.2.coefficient,p.2.positive,r.1,r.2.1,r.2.2,p.2.congruence⟩ : YasuharaUniformStep6.Core)) :=
    YasuharaUniformStep6.core_fromFields_primrec.comp
      ((Primrec.fst.comp (YasuharaUniformStep6.core_fields_primrec.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
              (input_congruence_primrec.comp (Primrec.snd.comp Primrec.fst))))))
  exact Primrec.option_map
    (YasuharaUniformStep4.both_primrec.comp hr (YasuharaUniformStep4.both_primrec.comp hu hl)) hs

theorem validateCore_restore (n : ℕ) (c : YasuharaUniformStep6.Core) :
    validateCore n c = (restoreCore n c).map YasuharaUniformStep6.coreCode := by
  unfold validateCore restoreCore
  rw [termCanonicalDecodeTokens_eq_decode,termCanonicalDecodeTokens_eq_decode,termCanonicalDecodeTokens_eq_decode]
  cases decodeTerm n c.residual <;> cases decodeTerm n c.upper <;> cases decodeTerm n c.lower <;> rfl

theorem restoreCore_encode {n : ℕ} (c : Yasuhara.Step6.Core n) :
    restoreCore n (YasuharaUniformStep6.coreCode c) = some c := by
  simp only [restoreCore,YasuharaUniformStep6.coreCode,decodeTerm_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreCore_sound (n : ℕ) (r : YasuharaUniformStep6.Core) (c : Yasuhara.Step6.Core n)
    (h : restoreCore n r = some c) : YasuharaUniformStep6.coreCode c = r := by
  cases ht : decodeTerm n r.residual with
  | none => simp [restoreCore,ht,YasuharaUniformStep4.both] at h
  | some t =>
    cases hu : decodeTerm n r.upper with
    | none => simp [restoreCore,ht,hu,YasuharaUniformStep4.both] at h
    | some u =>
      cases hl : decodeTerm n r.lower with
      | none => simp [restoreCore,ht,hu,hl,YasuharaUniformStep4.both] at h
      | some l =>
        have he : (⟨r.coefficient,r.positive,t,u,l,r.congruence⟩ : Yasuhara.Step6.Core n) = c := by
          simpa [restoreCore,ht,hu,hl,YasuharaUniformStep4.both] using h
        rw [← he]
        simp only [YasuharaUniformStep6.coreCode,decodeTerm_sound n r.residual t ht,
          decodeTerm_sound n r.upper u hu,decodeTerm_sound n r.lower l hl]

def validateBranch (n : ℕ) (b : YasuharaUniformStep6.Branch) : Option YasuharaUniformStep6.Branch :=
  (YasuharaUniformStep4.both (YasuharaUniformStep4.validateGuards n b.guards)
    (validateCore n b.core)).map (fun p => ⟨p.1,p.2⟩)

def restoreBranch (n : ℕ) (b : YasuharaUniformStep6.Branch) : Option (Yasuhara.Step6.Branch n) :=
  (YasuharaUniformStep4.both (YasuharaUniformStep2.restoreClause n b.guards)
    (restoreCore n b.core)).map (fun p => ⟨p.1,p.2⟩)

theorem validateBranch_primrec : Primrec₂ validateBranch :=
  (Primrec.option_map₁ YasuharaUniformStep6.branch_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (YasuharaUniformStep4.validateGuards_primrec.comp Primrec.fst
        (Primrec.fst.comp (YasuharaUniformStep6.branch_fields_primrec.comp Primrec.snd)))
      (validateCore_primrec.comp Primrec.fst
        (Primrec.snd.comp (YasuharaUniformStep6.branch_fields_primrec.comp Primrec.snd))))

theorem validateBranch_restore (n : ℕ) (b : YasuharaUniformStep6.Branch) :
    validateBranch n b = (restoreBranch n b).map YasuharaUniformStep6.branchCode := by
  unfold validateBranch restoreBranch
  rw [YasuharaUniformStep4.validateGuards_restore,validateCore_restore]
  cases YasuharaUniformStep2.restoreClause n b.guards <;>
    cases restoreCore n b.core <;> rfl

theorem restoreBranch_encode {n : ℕ} (b : Yasuhara.Step6.Branch n) :
    restoreBranch n (YasuharaUniformStep6.branchCode b) = some b := by
  simp only [restoreBranch,YasuharaUniformStep6.branchCode,YasuharaUniformStep2.restoreClause_encode,
    restoreCore_encode,YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreBranch_sound (n : ℕ) (r : YasuharaUniformStep6.Branch) (b : Yasuhara.Step6.Branch n)
    (h : restoreBranch n r = some b) : YasuharaUniformStep6.branchCode b = r := by
  cases hg : YasuharaUniformStep2.restoreClause n r.guards with
  | none => simp [restoreBranch,hg,YasuharaUniformStep4.both] at h
  | some gs =>
    cases hb : restoreCore n r.core with
    | none => simp [restoreBranch,hg,hb,YasuharaUniformStep4.both] at h
    | some body =>
      have he : (⟨gs,body⟩ : Yasuhara.Step6.Branch n) = b := by
        simpa [restoreBranch,hg,hb,YasuharaUniformStep4.both] using h
      have hgs : gs.map YasuharaUniformLiterals.positiveCode = r.guards :=
        YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) _ _ hg
      rw [← he]
      simp only [YasuharaUniformStep6.branchCode,hgs,restoreCore_sound n r.core body hb]

def validatePending (n : ℕ) := YasuharaUniformStep2.restoreList (validateBranch n)
def restorePending (n : ℕ) := YasuharaUniformStep2.restoreList (restoreBranch n)

theorem validatePending_primrec : Primrec₂ validatePending :=
  YasuharaUniformStep3.restoreList_primrec _ validateBranch_primrec

theorem validatePending_restore (n : ℕ) (bs : List YasuharaUniformStep6.Branch) :
    validatePending n bs = (restorePending n bs).map (List.map YasuharaUniformStep6.branchCode) := by
  unfold validatePending
  rw [show validateBranch n = (fun b => (restoreBranch n b).map YasuharaUniformStep6.branchCode)
    from funext (validateBranch_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ bs

theorem restorePending_encode {n : ℕ} (bs : List (Yasuhara.Step6.Branch n)) :
    restorePending n (bs.map YasuharaUniformStep6.branchCode) = some bs :=
  YasuharaUniformStep2.restoreList_encode _ _ restoreBranch_encode bs

theorem restorePending_sound (n : ℕ) (r : List YasuharaUniformStep6.Branch) (bs : List (Yasuhara.Step6.Branch n))
    (h : restorePending n r = some bs) : bs.map YasuharaUniformStep6.branchCode = r :=
  YasuharaUniformStep2.restoreList_sound _ _ (restoreBranch_sound n) r bs h

def validateOutput (n : ℕ) (o : YasuharaUniformStep6.Output) : Option YasuharaUniformStep6.Output :=
  (YasuharaUniformStep4.both (validatePending n o.pending) (YasuharaUniformStep6.validateIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

def restoreOutput (n : ℕ) (o : YasuharaUniformStep6.Output) : Option (Yasuhara.Step6.Output n) :=
  (YasuharaUniformStep4.both (restorePending n o.pending) (YasuharaUniformStep6.restoreIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

theorem validateOutput_primrec : Primrec₂ validateOutput :=
  (Primrec.option_map₁ YasuharaUniformStep6.output_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (validatePending_primrec.comp Primrec.fst (YasuharaUniformStep6.output_pending_primrec.comp Primrec.snd))
      (YasuharaUniformStep6.validateIndependent_primrec.comp Primrec.fst (YasuharaUniformStep6.output_independent_primrec.comp Primrec.snd)))

theorem validateOutput_restore (n : ℕ) (o : YasuharaUniformStep6.Output) :
    validateOutput n o = (restoreOutput n o).map YasuharaUniformStep6.outputCode := by
  unfold validateOutput restoreOutput
  rw [validatePending_restore,YasuharaUniformStep6.validateIndependent_restore]
  cases restorePending n o.pending <;> cases YasuharaUniformStep6.restoreIndependent n o.independent <;> rfl

theorem restoreOutput_encode {n : ℕ} (o : Yasuhara.Step6.Output n) :
    restoreOutput n (YasuharaUniformStep6.outputCode o) = some o := by
  simp only [restoreOutput,YasuharaUniformStep6.outputCode,restorePending_encode,YasuharaUniformStep6.restoreIndependent_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreOutput_sound (n : ℕ) (r : YasuharaUniformStep6.Output) (o : Yasuhara.Step6.Output n)
    (h : restoreOutput n r = some o) : YasuharaUniformStep6.outputCode o = r := by
  cases hp : restorePending n r.pending with
  | none => simp [restoreOutput,hp,YasuharaUniformStep4.both] at h
  | some bs =>
    cases hi : YasuharaUniformStep6.restoreIndependent n r.independent with
    | none => simp [restoreOutput,hp,hi,YasuharaUniformStep4.both] at h
    | some d =>
      have he : (⟨bs,d⟩ : Yasuhara.Step6.Output n) = o := by
        simpa [restoreOutput,hp,hi,YasuharaUniformStep4.both] using h
      rw [← he]
      simp only [YasuharaUniformStep6.outputCode,restorePending_sound n r.pending bs hp,
        YasuharaUniformStep6.restoreIndependent_sound n r.independent d hi]

def outputRun (n : ℕ) (d : YasuharaUniformStep6.Output) : Option Output := (validateOutput n d).map step7

theorem outputRun_primrec : Primrec₂ outputRun :=
  (Primrec.option_map₁ step7_primrec).comp validateOutput_primrec

theorem outputRun_correct (n : ℕ) (d : YasuharaUniformStep6.Output) :
    outputRun n d = (restoreOutput n d).map (fun e => outputCode (Yasuhara.Step7.step7 e)) := by
  unfold outputRun
  rw [validateOutput_restore]
  simp only [Option.map_map,Function.comp_def,step7_exact]

theorem outputRun_encode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    outputRun n (YasuharaUniformStep6.outputCode d) = some (outputCode (Yasuhara.Step7.step7 d)) := by
  rw [outputRun_correct,restoreOutput_encode]; rfl
/-- Canonical raw fields use exactly the existing Step 6 Output code. -/
def canonicalOutput (code : ℕ) : Option YasuharaUniformStep6.Output :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalOutput_primrec : Primrec canonicalOutput := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep6.Output) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalOutput_encode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    canonicalOutput (YasuharaStep6Computability.packOutput d) = some (YasuharaUniformStep6.outputCode d) := by
  rw [← YasuharaUniformStep6.outputCode_encode]
  simp [canonicalOutput,Encodable.encodek]

theorem canonicalOutput_sound (code : ℕ) (d : YasuharaUniformStep6.Output)
    (h : canonicalOutput code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep6.Output) code with
  | none => simp [canonicalOutput,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalOutput,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalOutput,hd,he] at h

def step7Number (n code : ℕ) : Option ℕ :=
  (canonicalOutput code).bind (fun d => (outputRun n d).map Encodable.encode)

theorem step7Number_primrec : Primrec₂ step7Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep6.Output) =>
      (outputRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (outputRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalOutput_primrec.comp Primrec.snd) hs

theorem step7Number_computable : Computable₂ step7Number := step7Number_primrec.to_comp

theorem step7Number_encode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    step7Number n (YasuharaStep6Computability.packOutput d) =
      some (YasuharaStep7Computability.packOutput (Yasuhara.Step7.step7 d)) := by
  simp [step7Number,canonicalOutput_encode,outputRun_encode,outputCode_encode]

theorem step7Number_decode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    (step7Number n (YasuharaStep6Computability.packOutput d)).bind (YasuharaStep7Computability.unpackOutput n) =
      some (Yasuhara.Step7.step7 d) := by
  rw [step7Number_encode]
  exact YasuharaStep7Computability.unpack_packOutput _

theorem step7Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step6.Output n) :
    step7Number n (YasuharaStep6Computability.packOutput d) =
      YasuharaStep7Computability.step7Number n (YasuharaStep6Computability.packOutput d) := by
  rw [step7Number_encode,YasuharaStep7Computability.step7Number_encode]

theorem step7Number_sound (n code out : ℕ) (h : step7Number n code = some out) :
    ∃ d : Yasuhara.Step6.Output n, YasuharaStep6Computability.packOutput d = code ∧
      out = YasuharaStep7Computability.packOutput (Yasuhara.Step7.step7 d) := by
  cases hc : canonicalOutput code with
  | none => simp [step7Number,hc] at h
  | some raw =>
    have hr : (outputRun n raw).map Encodable.encode = some out := by simpa [step7Number,hc] using h
    rw [outputRun_correct] at hr
    cases hd : restoreOutput n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step7.step7 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep6.outputCode_encode,restoreOutput_sound n raw d hd]
        exact canonicalOutput_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step7Number_accepts_iff (n code : ℕ) :
    (∃ out, step7Number n code = some out) ↔ ∃ d : Yasuhara.Step6.Output n, YasuharaStep6Computability.packOutput d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step7Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step7Number_encode d⟩

theorem step7Number_reject (n code : ℕ) (h : YasuharaStep6Computability.unpackOutput n code = none) :
    step7Number n code = none := by
  cases hs : step7Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step7Number_sound n code out hs
    rw [← hd,YasuharaStep6Computability.unpack_packOutput] at h
    cases h

/-- Uniform pipeline composition, including all rejection paths. -/
def firstSevenNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep6.firstSixNumber n code).bind (step7Number n)

theorem firstSevenNumber_primrec : Primrec₂ firstSevenNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step7Number p.1 d) :=
    step7Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep6.firstSixNumber_primrec hs

theorem firstSevenNumber_computable : Computable₂ firstSevenNumber := firstSevenNumber_primrec.to_comp

theorem firstSevenNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep6.firstSixNumber n code).bind (step7Number n) = firstSevenNumber n code := rfl

theorem firstSevenNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstSevenNumber n (Encodable.encode q) =
      some (YasuharaStep7Computability.packOutput (Yasuhara.Step7.firstSeven q)) := by
  unfold firstSevenNumber
  rw [YasuharaUniformStep6.firstSixNumber_encode]
  exact step7Number_encode (Yasuhara.Step6.firstSix q)

theorem firstSevenNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstSevenNumber n (Encodable.encode q)).bind (YasuharaStep7Computability.unpackOutput n) =
      some (Yasuhara.Step7.firstSeven q) := by
  rw [firstSevenNumber_encode]
  exact YasuharaStep7Computability.unpack_packOutput _

theorem firstSevenNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstSevenNumber n (Encodable.encode q) = YasuharaStep7Computability.firstSevenNumber n (Encodable.encode q) := by
  rw [firstSevenNumber_encode,YasuharaStep7Computability.firstSevenNumber_encode]

theorem firstSevenNumber_sound (n code out : ℕ) (h : firstSevenNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep7Computability.packOutput (Yasuhara.Step7.firstSeven q) := by
  cases hs : YasuharaUniformStep6.firstSixNumber n code with
  | none => simp [firstSevenNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep6.firstSixNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstSevenNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstSevenNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstSevenNumber n code = none := by
  unfold firstSevenNumber
  rw [YasuharaUniformStep6.firstSixNumber_reject n code h]; rfl

theorem step7Number_semantics (n code out : ℕ) (h : step7Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step6.Output n, ∃ o : Yasuhara.Step7.Output n,
      YasuharaStep6Computability.unpackOutput n code = some d ∧
      YasuharaStep7Computability.unpackOutput n out = some o ∧
      o.toStep6.toStep5.WellFormed ∧ (o.eval ρ ↔ d.eval ρ) := by
  obtain ⟨d,hd,ho⟩ := step7Number_sound n code out h
  refine ⟨d,Yasuhara.Step7.step7 d,?_,?_,Yasuhara.Step6.Output.full_shape _,Yasuhara.Step7.step7_correct d ρ⟩
  · rw [← hd]; exact YasuharaStep6Computability.unpack_packOutput _
  · rw [ho]; exact YasuharaStep7Computability.unpack_packOutput _

theorem firstSevenNumber_semantics (n code out : ℕ) (h : firstSevenNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step7.Output n,
      Encodable.decode code = some q ∧ YasuharaStep7Computability.unpackOutput n out = some o ∧
      o.toStep6.toStep5.WellFormed ∧ o.toStep6.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstSevenNumber_sound n code out h
  refine ⟨q,Yasuhara.Step7.firstSeven q,?_,?_,Yasuhara.Step7.firstSeven_full_shape q,
    Yasuhara.Step7.firstSeven_bounded q,Yasuhara.Step7.firstSeven_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep7Computability.unpack_packOutput _

theorem firstSevenNumber_render_semantics (n code out : ℕ) (h : firstSevenNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step7.Output n,
      Encodable.decode code = some q ∧ YasuharaStep7Computability.unpackOutput n out = some o ∧
      ((Yasuhara.Step7.render o).eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧
      (Yasuhara.Step7.render o).quantifierCount = o.pending.length := by
  obtain ⟨q,hq,ho⟩ := firstSevenNumber_sound n code out h
  refine ⟨q,Yasuhara.Step7.firstSeven q,?_,?_,Yasuhara.Step7.firstSeven_render_correct q ρ,
    Yasuhara.Step7.render_quantifiers _⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep7Computability.unpack_packOutput _

theorem normalizeCore_pointwise {n : ℕ} (c : Yasuhara.Step6.Core n) (y : ℕ) (ρ : Env n) :
    (∃ d ∈ Yasuhara.Step7.normalizeCore c, d.eval y ρ) ↔ Yasuhara.Step7.imageBody c y ρ :=
  Yasuhara.Step7.normalizeCore_pointwise c y ρ

theorem independent_unchanged (o : YasuharaUniformStep6.Output) : (step7 o).independent = o.independent := rfl

theorem processBranch_guards (b : YasuharaUniformStep6.Branch) (r : Branch) (h : r ∈ processBranch b) :
    r.guards = b.guards := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem duplicate_branches_regression (bs : List YasuharaUniformStep6.Branch) :
    (step7 ⟨bs ++ bs,[]⟩).pending = (step7 ⟨bs,[]⟩).pending ++ (step7 ⟨bs,[]⟩).pending := by
  simp only [step7,List.flatMap_append]

theorem two_residues_regression :
    (normalizeCore ⟨1,by decide,[Encoding.Token.zero],[Encoding.Token.succ,Encoding.Token.zero],
      [Encoding.Token.zero],⟨2,by decide,4,by decide,0⟩⟩).length = 2 := by decide

theorem inconsistent_regression :
    normalizeCore ⟨1,by decide,[Encoding.Token.zero],[Encoding.Token.succ,Encoding.Token.zero],
      [Encoding.Token.zero],⟨2,by decide,4,by decide,1⟩⟩ = [] := by
  have h : residueValues ⟨1,by decide,[Encoding.Token.zero],[Encoding.Token.succ,Encoding.Token.zero],
      [Encoding.Token.zero],⟨2,by decide,4,by decide,1⟩⟩ = [] := by decide
  simp only [normalizeCore,h,List.map_nil]

theorem modulus_one_regression :
    (normalizeCore ⟨1,by decide,[Encoding.Token.zero],[Encoding.Token.succ,Encoding.Token.zero],
      [Encoding.Token.zero],⟨1,by decide,1,by decide,0⟩⟩).length = 1 := by decide

theorem candidate_wrapping_regression (c : YasuharaUniformStep6.Core) (i : ℕ) :
    candidateData c (i % c.congruence.modulus) = candidateData c i := by
  simp only [candidateData,Nat.mod_mod]

theorem malformed_residual_rejected (n : ℕ) (c : YasuharaUniformStep6.Core)
    (h : decodeTerm n c.residual = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode,h]
  simp [YasuharaUniformStep4.both]

theorem malformed_upper_rejected (n : ℕ) (c : YasuharaUniformStep6.Core)
    (h : decodeTerm n c.upper = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode n c.upper,h]
  simp [YasuharaUniformStep4.both]

theorem malformed_lower_rejected (n : ℕ) (c : YasuharaUniformStep6.Core)
    (h : decodeTerm n c.lower = none) : validateCore n c = none := by
  unfold validateCore
  rw [termCanonicalDecodeTokens_eq_decode n c.lower,h]
  simp [YasuharaUniformStep4.both]

theorem inconsistent_scope_zero_rejected :
    validateCore 0 ⟨1,by decide,[Encoding.Token.var,Encoding.Token.indexEnd],
      [Encoding.Token.zero],[Encoding.Token.zero],⟨2,by decide,4,by decide,1⟩⟩ = none := by
  apply malformed_residual_rejected
  rfl

theorem empty_output_regression (n : ℕ) :
    (step7Number n (YasuharaStep6Computability.packOutput (⟨[],[]⟩ : Yasuhara.Step6.Output n))).bind
      (YasuharaStep7Computability.unpackOutput n) = some ⟨[],[]⟩ := by
  rw [step7Number_decode]; rfl

theorem true_scope_zero_regression :
    (firstSevenNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep7Computability.unpackOutput 0) =
      some ⟨[],[[]]⟩ := by
  rw [firstSevenNumber_decode]; rfl

theorem false_scope_zero_regression :
    (firstSevenNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaStep7Computability.unpackOutput 0) =
      some ⟨[],[]⟩ := by
  rw [firstSevenNumber_decode]; rfl

theorem canonicalOutput_reject (code : ℕ) (r : YasuharaUniformStep6.Output)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalOutput code = none := by
  simp [canonicalOutput,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep7
