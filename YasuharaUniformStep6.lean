module

public import YasuharaUniformStep5
public import YasuharaStep6Computability

/-!
Scope-uniform processing of all Step 6 missing-constraint cases.
The original finite congruence test, exact syntax and branch order are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep6

structure Core where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : TermTokens
  upper : TermTokens
  lower : TermTokens
  congruence : Yasuhara.Step3.Constraint

inductive Result where
  | discharged : YasuharaUniformLiterals.DNFCode → Result
  | pending : Core → Result

structure Branch where
  guards : List YasuharaUniformLiterals.PositiveCode
  core : Core

structure Output where
  pending : List Branch
  independent : YasuharaUniformLiterals.DNFCode

def testCongruence (c : Yasuhara.Step3.Constraint) : YasuharaUniformLiterals.DNFCode :=
  if Yasuhara.Step3.solvable c.modulus c.coefficient c.residue then [[]] else []

def keepCore (b : YasuharaUniformStep5.Body) (u l : TermTokens) (c : Yasuhara.Step3.Constraint) : Core :=
  ⟨b.coefficient,b.positive,b.residual,u,l,c⟩

def shiftCore (b : YasuharaUniformStep5.Body) (u : TermTokens) (c : Yasuhara.Step3.Constraint) : Core :=
  ⟨b.coefficient,b.positive,YasuharaUniformLiterals.succCode b.residual,
    YasuharaUniformLiterals.succCode u,[Encoding.Token.zero],c⟩

def imageCore (b : YasuharaUniformStep5.Body) (u l : TermTokens) : Core :=
  ⟨1,by decide,b.residual,u,l,⟨1,by decide,b.coefficient,b.positive,0⟩⟩

def normalize (b : YasuharaUniformStep5.Body) : Result :=
  match b.upper,b.lower,b.congruence with
  | none,none,none => .discharged [[]]
  | some u,none,none => .discharged [[YasuharaUniformStep4.positiveLt b.residual u]]
  | none,some _,none => .discharged [[]]
  | none,none,some c => .discharged (testCongruence c)
  | none,some _,some c => .discharged (testCongruence c)
  | some u,none,some c => .pending (shiftCore b u c)
  | some u,some l,none =>
    if b.coefficient = 1 then .discharged [[YasuharaUniformStep4.positiveLt (YasuharaUniformLiterals.succCode l) u,
      YasuharaUniformStep4.positiveLt b.residual u]]
    else .pending (imageCore b u l)
  | some u,some l,some c => .pending (keepCore b u l c)

def Output.merge (a b : Output) : Output := ⟨a.pending ++ b.pending,a.independent ++ b.independent⟩

def attach (gs : List YasuharaUniformLiterals.PositiveCode) : Result → Output
  | .discharged d => ⟨[],d.map (fun g => gs ++ g)⟩
  | .pending c => ⟨[⟨gs,c⟩],[]⟩

def processBranch (b : YasuharaUniformStep5.Branch) : Output := attach b.guards (normalize b.body)

def processBranches : List YasuharaUniformStep5.Branch → Output
  | [] => ⟨[],[]⟩
  | b :: bs => Output.merge (processBranch b) (processBranches bs)

def step6 (o : YasuharaUniformStep5.Output) : Output :=
  Output.merge (processBranches o.pending) ⟨[],o.independent⟩

abbrev CoreFields := PositiveCoefficient × TermTokens × TermTokens × TermTokens × Yasuhara.Step3.Constraint

def coreEquiv : Core  ≃ CoreFields  where
  toFun c := (⟨c.coefficient, c.positive⟩, c.residual, c.upper, c.lower, c.congruence)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l, c⟩; rfl

instance corePrimcodable : Primcodable (Core ) :=
  Primcodable.ofEquiv (CoreFields ) (coreEquiv )

theorem core_fields_primrec : Primrec (coreEquiv ) := Primrec.of_equiv

theorem core_fromFields_primrec : Primrec (coreEquiv ).symm := Primrec.of_equiv_symm

abbrev ResultFields := YasuharaUniformLiterals.DNFCode ⊕ Core 

def resultEquiv : Result  ≃ ResultFields  where
  toFun r := match r with
    | .discharged d => .inl d
    | .pending c => .inr c
  invFun r := match r with
    | .inl d => .discharged d
    | .inr c => .pending c
  left_inv r := by cases r <;> rfl
  right_inv r := by cases r <;> rfl

instance resultPrimcodable : Primcodable (Result ) :=
  Primcodable.ofEquiv (ResultFields ) (resultEquiv )

theorem result_fields_primrec : Primrec (resultEquiv ) := Primrec.of_equiv

theorem result_fromFields_primrec : Primrec (resultEquiv ).symm := Primrec.of_equiv_symm

theorem discharged_primrec : Primrec (@Result.discharged ) :=
  (result_fromFields_primrec ).comp sumLeft_primrec

theorem pending_primrec : Primrec (@Result.pending ) :=
  (result_fromFields_primrec ).comp sumRight_primrec

theorem body_positive_primrec :
    Primrec (fun b : YasuharaUniformStep5.Body => (⟨b.coefficient, b.positive⟩ : PositiveCoefficient)) :=
  Primrec.fst.comp (YasuharaUniformStep5.body_fields_primrec )

theorem body_coefficient_primrec : Primrec (@YasuharaUniformStep5.Body.coefficient ) :=
  positiveCoefficient_value_primrec.comp (body_positive_primrec )

theorem body_residual_primrec : Primrec (@YasuharaUniformStep5.Body.residual ) :=
  Primrec.fst.comp (Primrec.snd.comp (YasuharaUniformStep5.body_fields_primrec ))

theorem testCongruence_primrec : Primrec (@testCongruence ) := by
  have ht : Primrec (fun c : Yasuhara.Step3.Constraint => Yasuhara.Step3.solvable c.modulus c.coefficient c.residue) :=
    YasuharaCongruence.solvable_primrec.comp (YasuharaCongruence.modulus_primrec.pair (YasuharaCongruence.coefficient_primrec.pair YasuharaCongruence.residue_primrec))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const true))
    (Primrec.const ([[]] : YasuharaUniformLiterals.DNFCode)) (Primrec.const ([] : YasuharaUniformLiterals.DNFCode))

theorem keepCore_primrec : Primrec (fun p : YasuharaUniformStep5.Body × TermTokens × TermTokens × Yasuhara.Step3.Constraint =>
    keepCore p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (core_fromFields_primrec ).comp (((body_positive_primrec ).comp Primrec.fst).pair
    (((body_residual_primrec ).comp Primrec.fst).pair Primrec.snd))

theorem shiftCore_primrec : Primrec (fun p : YasuharaUniformStep5.Body × TermTokens × Yasuhara.Step3.Constraint =>
    shiftCore p.1 p.2.1 p.2.2) :=
  (core_fromFields_primrec ).comp (((body_positive_primrec ).comp Primrec.fst).pair
    (((YasuharaUniformLiterals.succCode_primrec).comp ((body_residual_primrec ).comp Primrec.fst)).pair
      (((YasuharaUniformLiterals.succCode_primrec).comp (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.const ([Encoding.Token.zero] : TermTokens)).pair (Primrec.snd.comp Primrec.snd)))))

theorem imageConstraint_primrec :
    Primrec (fun b : YasuharaUniformStep5.Body =>
      (⟨1, by decide, b.coefficient, b.positive, 0⟩ : Yasuhara.Step3.Constraint)) :=
  YasuharaCongruence.constraint_fromFields_primrec.comp ((Primrec.const (⟨1, by decide⟩ : PositiveCoefficient)).pair
    ((body_positive_primrec ).pair (Primrec.const 0)))

theorem imageCore_primrec : Primrec (fun p : YasuharaUniformStep5.Body × TermTokens × TermTokens => imageCore p.1 p.2.1 p.2.2) :=
  (core_fromFields_primrec ).comp ((Primrec.const (⟨1, by decide⟩ : PositiveCoefficient)).pair
    (((body_residual_primrec ).comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair
        ((imageConstraint_primrec ).comp Primrec.fst)))))

def noUpper (b : YasuharaUniformStep5.Body) : Result  :=
  b.congruence.elim (.discharged [[]]) (fun c => .discharged (testCongruence c))

theorem noUpper_primrec : Primrec (noUpper ) := by
  have hs : Primrec₂ (fun (_ : YasuharaUniformStep5.Body) (c : Yasuhara.Step3.Constraint) =>
      Result.discharged (testCongruence c)) :=
    (discharged_primrec ).comp ((testCongruence_primrec ).comp Primrec.snd)
  exact YasuharaStep6Computability.optionElim_primrec _ _ _ (YasuharaUniformStep5.body_congruence_primrec )
    (Primrec.const (Result.discharged ([[]] : YasuharaUniformLiterals.DNFCode))) hs

abbrev UpperInput := YasuharaUniformStep5.Body × TermTokens
abbrev IntervalInput := UpperInput  × TermTokens

def interval (p : IntervalInput ) : Result  :=
  if p.1.1.coefficient = 1 then .discharged [[YasuharaUniformStep4.positiveLt (YasuharaUniformLiterals.succCode p.2) p.1.2, YasuharaUniformStep4.positiveLt p.1.1.residual p.1.2]]
  else .pending (imageCore p.1.1 p.1.2 p.2)

theorem interval_primrec : Primrec (interval ) := by
  have hl : Primrec (fun p : IntervalInput  => YasuharaUniformStep4.positiveLt (YasuharaUniformLiterals.succCode p.2) p.1.2) :=
    (YasuharaUniformStep4.positiveLt_primrec).comp ((YasuharaUniformLiterals.succCode_primrec).comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : IntervalInput  => YasuharaUniformStep4.positiveLt p.1.1.residual p.1.2) :=
    (YasuharaUniformStep4.positiveLt_primrec).comp ((body_residual_primrec ).comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
  have hd : Primrec (fun p : IntervalInput  => Result.discharged [[YasuharaUniformStep4.positiveLt (YasuharaUniformLiterals.succCode p.2) p.1.2,
      YasuharaUniformStep4.positiveLt p.1.1.residual p.1.2]]) :=
    (discharged_primrec ).comp (YasuharaLiterals.singleton_primrec.comp
      (Primrec.list_cons.comp hl (YasuharaLiterals.singleton_primrec.comp hr)))
  have hp : Primrec (fun p : IntervalInput  => Result.pending (imageCore p.1.1 p.1.2 p.2)) :=
    (pending_primrec ).comp ((imageCore_primrec ).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp ((body_coefficient_primrec ).comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const 1)) hd hp

def upperNoCong (p : UpperInput ) : Result  :=
  p.1.lower.elim (.discharged [[YasuharaUniformStep4.positiveLt p.1.residual p.2]]) (fun l => interval  (p, l))

theorem upperNoCong_primrec : Primrec (upperNoCong ) := by
  have hz : Primrec (fun p : UpperInput  => Result.discharged [[YasuharaUniformStep4.positiveLt p.1.residual p.2]]) :=
    (discharged_primrec ).comp ((YasuharaLiterals.singleton_primrec.comp YasuharaLiterals.singleton_primrec).comp
      ((YasuharaUniformStep4.positiveLt_primrec).comp ((body_residual_primrec ).comp Primrec.fst) Primrec.snd))
  have hs : Primrec₂ (fun (p : UpperInput ) (l : TermTokens) => interval  (p, l)) := interval_primrec 
  exact YasuharaStep6Computability.optionElim_primrec _ _ _ ((YasuharaUniformStep5.body_lower_primrec ).comp Primrec.fst) hz hs

abbrev CongInput := UpperInput  × Yasuhara.Step3.Constraint

def upperWithCong (p : CongInput ) : Result  :=
  p.1.1.lower.elim (.pending (shiftCore p.1.1 p.1.2 p.2))
    (fun l => .pending (keepCore p.1.1 p.1.2 l p.2))

theorem upperWithCong_primrec : Primrec (upperWithCong ) := by
  have hz : Primrec (fun p : CongInput  => Result.pending (shiftCore p.1.1 p.1.2 p.2)) :=
    (pending_primrec ).comp ((shiftCore_primrec ).comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  have hs : Primrec₂ (fun (p : CongInput ) (l : TermTokens) => Result.pending (keepCore p.1.1 p.1.2 l p.2)) :=
    (pending_primrec ).comp ((keepCore_primrec ).comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))))
  exact YasuharaStep6Computability.optionElim_primrec _ _ _ ((YasuharaUniformStep5.body_lower_primrec ).comp (Primrec.fst.comp Primrec.fst)) hz hs

def withUpper (p : UpperInput ) : Result  :=
  p.1.congruence.elim (upperNoCong  p) (fun c => upperWithCong  (p, c))

theorem withUpper_primrec : Primrec (withUpper ) := by
  have hs : Primrec₂ (fun (p : UpperInput ) (c : Yasuhara.Step3.Constraint) => upperWithCong  (p, c)) := upperWithCong_primrec 
  exact YasuharaStep6Computability.optionElim_primrec _ _ _ ((YasuharaUniformStep5.body_congruence_primrec ).comp Primrec.fst) (upperNoCong_primrec ) hs

def normalizeData (b : YasuharaUniformStep5.Body) : Result  :=
  b.upper.elim (noUpper  b) (fun u => withUpper  (b, u))

theorem normalizeData_eq (b : YasuharaUniformStep5.Body) : normalizeData  b = normalize b := by
  rcases b with ⟨k, hk, r, u, l, c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem normalizeData_primrec : Primrec (normalizeData ) := by
  have hs : Primrec₂ (fun (b : YasuharaUniformStep5.Body) (u : TermTokens) => withUpper  (b, u)) := withUpper_primrec 
  exact YasuharaStep6Computability.optionElim_primrec _ _ _ (YasuharaUniformStep5.body_upper_primrec ) (noUpper_primrec ) hs

theorem normalize_primrec : Primrec (@normalize ) :=
  Primrec.of_eq (normalizeData_primrec ) (normalizeData_eq )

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

theorem output_pending_primrec : Primrec (@Output.pending ) := Primrec.fst.comp (output_fields_primrec )

theorem output_independent_primrec : Primrec (@Output.independent ) := Primrec.snd.comp (output_fields_primrec )

theorem merge_primrec : Primrec₂ (@Output.merge ) :=
  (output_fromFields_primrec ).comp
    ((Primrec.list_append.comp ((output_pending_primrec ).comp Primrec.fst) ((output_pending_primrec ).comp Primrec.snd)).pair
      (Primrec.list_append.comp ((output_independent_primrec ).comp Primrec.fst) ((output_independent_primrec ).comp Primrec.snd)))

def attachFields (p : List YasuharaUniformLiterals.PositiveCode × ResultFields ) : Output  :=
  p.2.elim (fun d => ⟨[], d.map (fun g => p.1 ++ g)⟩) (fun c => ⟨[⟨p.1, c⟩], []⟩)

theorem attachFields_primrec : Primrec (attachFields ) := by
  have hg : Primrec₂ (fun (p : (List YasuharaUniformLiterals.PositiveCode × ResultFields ) × YasuharaUniformLiterals.DNFCode) (g : List YasuharaUniformLiterals.PositiveCode) => p.1.1 ++ g) :=
    Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hl : Primrec₂ (fun (p : List YasuharaUniformLiterals.PositiveCode × ResultFields ) (d : YasuharaUniformLiterals.DNFCode) =>
      (⟨[], d.map (fun g => p.1 ++ g)⟩ : Output )) :=
    (output_fromFields_primrec ).comp ((Primrec.const ([] : List (Branch ))).pair (Primrec.list_map Primrec.snd hg))
  have hr : Primrec₂ (fun (p : List YasuharaUniformLiterals.PositiveCode × ResultFields ) (c : Core ) =>
      (⟨[⟨p.1, c⟩], []⟩ : Output )) :=
    (output_fromFields_primrec ).comp
      ((YasuharaLiterals.singleton_primrec.comp ((branch_fromFields_primrec ).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).pair
        (Primrec.const ([] : YasuharaUniformLiterals.DNFCode)))
  have h := sumCase_primrec _ _ _ Primrec.snd hl hr
  exact Primrec.of_eq h (fun p => by rcases p with ⟨g, r⟩; cases r <;> rfl)

theorem attach_primrec : Primrec₂ (@attach ) := by
  have h := (attachFields_primrec ).comp (Primrec.fst.pair ((result_fields_primrec ).comp Primrec.snd))
  exact Primrec.of_eq h (fun p => by rcases p with ⟨g, r⟩; cases r <;> rfl)

theorem processBranch_primrec : Primrec (@processBranch ) :=
  (attach_primrec ).comp (Primrec.fst.comp (YasuharaUniformStep5.branch_fields_primrec ))
    ((normalize_primrec ).comp (Primrec.snd.comp (YasuharaUniformStep5.branch_fields_primrec )))

def processFold (bs : List (YasuharaUniformStep5.Branch)) : Output  :=
  bs.foldr (fun b tail => Output.merge (processBranch b) tail) ⟨[], []⟩

theorem processFold_eq (bs : List (YasuharaUniformStep5.Branch)) : processFold  bs = processBranches bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Output.merge (processBranch b) (processFold  bs) = Output.merge (processBranch b) (processBranches bs)
    rw [ih]

theorem processBranches_primrec : Primrec (@processBranches ) := by
  have hs : Primrec₂ (fun (_ : List (YasuharaUniformStep5.Branch)) (p : YasuharaUniformStep5.Branch × Output ) =>
      Output.merge (processBranch p.1) p.2) :=
    (merge_primrec ).comp ((processBranch_primrec ).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h : Primrec (processFold ) := Primrec.list_foldr Primrec.id (Primrec.const (⟨[], []⟩ : Output )) hs
  exact Primrec.of_eq h (processFold_eq )

theorem step6_primrec : Primrec (@step6 ) :=
  (merge_primrec ).comp ((processBranches_primrec ).comp (YasuharaUniformStep5.output_pending_primrec ))
    ((output_fromFields_primrec ).comp ((Primrec.const ([] : List (Branch ))).pair (YasuharaUniformStep5.output_independent_primrec )))

def coreCode {n : ℕ} (c : Yasuhara.Step6.Core n) : Core :=
  ⟨c.coefficient,c.positive,Encoding.encodeTerm c.residual,Encoding.encodeTerm c.upper,
    Encoding.encodeTerm c.lower,c.congruence⟩

def resultCode {n : ℕ} : Yasuhara.Step6.Result n → Result
  | .discharged d => .discharged (YasuharaUniformLiterals.dnfCode d)
  | .pending c => .pending (coreCode c)

def branchCode {n : ℕ} (b : Yasuhara.Step6.Branch n) : Branch :=
  ⟨b.guards.map YasuharaUniformLiterals.positiveCode,coreCode b.core⟩

def outputCode {n : ℕ} (o : Yasuhara.Step6.Output n) : Output :=
  ⟨o.pending.map branchCode,YasuharaUniformLiterals.dnfCode o.independent⟩

theorem coreCode_encode {n : ℕ} (c : Yasuhara.Step6.Core n) :
    Encodable.encode (coreCode c) = Encodable.encode c := rfl

theorem branchCode_encode {n : ℕ} (b : Yasuhara.Step6.Branch n) :
    Encodable.encode (branchCode b) = Encodable.encode b := by
  change Nat.pair (Encodable.encode (b.guards.map YasuharaUniformLiterals.positiveCode))
    (Encodable.encode (coreCode b.core)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,coreCode_encode]
  rfl

theorem outputCode_encode {n : ℕ} (o : Yasuhara.Step6.Output n) :
    Encodable.encode (outputCode o) = YasuharaStep6Computability.packOutput o := by
  change Nat.pair (Encodable.encode (o.pending.map branchCode))
    (Encodable.encode (YasuharaUniformLiterals.dnfCode o.independent)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ branchCode_encode,YasuharaUniformLiterals.dnfCode_encode]
  rfl

theorem testCongruence_exact (n : ℕ) (c : Yasuhara.Step3.Constraint) :
    testCongruence c = YasuharaUniformLiterals.dnfCode (Yasuhara.Step6.testCongruence (n := n) c) := by
  cases h : Yasuhara.Step3.solvable c.modulus c.coefficient c.residue <;>
    simp [testCongruence,Yasuhara.Step6.testCongruence,h,YasuharaUniformLiterals.dnfCode]

theorem keepCore_exact {n : ℕ} (b : Yasuhara.Step5.Body n) (u l : Term n) (c : Yasuhara.Step3.Constraint) :
    keepCore (YasuharaUniformStep5.bodyCode b) (Encoding.encodeTerm u) (Encoding.encodeTerm l) c =
      coreCode (Yasuhara.Step6.keepCore b u l c) := rfl

theorem shiftCore_exact {n : ℕ} (b : Yasuhara.Step5.Body n) (u : Term n) (c : Yasuhara.Step3.Constraint) :
    shiftCore (YasuharaUniformStep5.bodyCode b) (Encoding.encodeTerm u) c =
      coreCode (Yasuhara.Step6.shiftCore b u c) := rfl

theorem imageCore_exact {n : ℕ} (b : Yasuhara.Step5.Body n) (u l : Term n) :
    imageCore (YasuharaUniformStep5.bodyCode b) (Encoding.encodeTerm u) (Encoding.encodeTerm l) =
      coreCode (Yasuhara.Step6.imageCore b u l) := rfl

theorem normalize_exact {n : ℕ} (b : Yasuhara.Step5.Body n) :
    normalize (YasuharaUniformStep5.bodyCode b) = resultCode (Yasuhara.Step6.normalize b) := by
  rcases b with ⟨k,hk,r,u,l,c⟩
  cases u <;> cases l <;> cases c <;>
    simp [normalize,YasuharaUniformStep5.bodyCode,Yasuhara.Step6.normalize,resultCode,coreCode,
      keepCore,shiftCore,imageCore,Yasuhara.Step6.keepCore,Yasuhara.Step6.shiftCore,Yasuhara.Step6.imageCore,
      testCongruence,Yasuhara.Step6.testCongruence,YasuharaUniformLiterals.dnfCode,
      YasuharaUniformLiterals.positiveCode,
      YasuharaUniformStep4.positiveLt,YasuharaUniformLiterals.succCode,Encoding.encodeTerm,apply_ite]
  all_goals split <;> simp_all [YasuharaUniformLiterals.positiveCode,Encoding.encodeTerm]

theorem merge_exact {n : ℕ} (a b : Yasuhara.Step6.Output n) :
    Output.merge (outputCode a) (outputCode b) = outputCode (Yasuhara.Step6.Output.merge a b) := by
  simp only [Output.merge,outputCode,Yasuhara.Step6.Output.merge,YasuharaUniformLiterals.dnfCode,List.map_append]

theorem attach_exact {n : ℕ} (gs : Yasuhara.Clause n) (r : Yasuhara.Step6.Result n) :
    attach (gs.map YasuharaUniformLiterals.positiveCode) (resultCode r) =
      outputCode (Yasuhara.Step6.attach gs r) := by
  cases r with
  | discharged d =>
    simp only [attach,resultCode,outputCode,Yasuhara.Step6.attach,YasuharaUniformLiterals.dnfCode,
      List.map_nil,List.map_map,Function.comp_def,List.map_append]
  | pending c => rfl

theorem processBranch_exact {n : ℕ} (b : Yasuhara.Step5.Branch n) :
    processBranch (YasuharaUniformStep5.branchCode b) = outputCode (Yasuhara.Step6.processBranch b) := by
  change attach (b.guards.map YasuharaUniformLiterals.positiveCode)
    (normalize (YasuharaUniformStep5.bodyCode b.body)) = _
  rw [normalize_exact,attach_exact]
  rfl

theorem processBranches_exact {n : ℕ} (bs : List (Yasuhara.Step5.Branch n)) :
    processBranches (bs.map YasuharaUniformStep5.branchCode) = outputCode (Yasuhara.Step6.processBranches bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,processBranches,Yasuhara.Step6.processBranches,processBranch_exact,ih,merge_exact]

theorem step6_exact {n : ℕ} (o : Yasuhara.Step5.Output n) :
    step6 (YasuharaUniformStep5.outputCode o) = outputCode (Yasuhara.Step6.step6 o) := by
  change Output.merge (processBranches (o.pending.map YasuharaUniformStep5.branchCode))
    (outputCode (⟨[],o.independent⟩ : Yasuhara.Step6.Output n)) = _
  rw [processBranches_exact,merge_exact]
  rfl

/-- Validate every field before a branch can be discharged. -/
def validateBranch (n : ℕ) (b : YasuharaUniformStep5.Branch) : Option YasuharaUniformStep5.Branch :=
  (YasuharaUniformStep4.both (YasuharaUniformStep4.validateGuards n b.guards)
    (YasuharaUniformStep5.validateBody n b.body)).map (fun p => ⟨p.1,p.2⟩)

def restoreBranch (n : ℕ) (b : YasuharaUniformStep5.Branch) : Option (Yasuhara.Step5.Branch n) :=
  (YasuharaUniformStep4.both (YasuharaUniformStep2.restoreClause n b.guards)
    (YasuharaUniformStep5.restoreBody n b.body)).map (fun p => ⟨p.1,p.2⟩)

theorem validateBranch_primrec : Primrec₂ validateBranch :=
  (Primrec.option_map₁ YasuharaUniformStep5.branch_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (YasuharaUniformStep4.validateGuards_primrec.comp Primrec.fst
        (Primrec.fst.comp (YasuharaUniformStep5.branch_fields_primrec.comp Primrec.snd)))
      (YasuharaUniformStep5.validateBody_primrec.comp Primrec.fst
        (Primrec.snd.comp (YasuharaUniformStep5.branch_fields_primrec.comp Primrec.snd))))

theorem validateBranch_restore (n : ℕ) (b : YasuharaUniformStep5.Branch) :
    validateBranch n b = (restoreBranch n b).map YasuharaUniformStep5.branchCode := by
  unfold validateBranch restoreBranch
  rw [YasuharaUniformStep4.validateGuards_restore,YasuharaUniformStep5.validateBody_restore]
  cases YasuharaUniformStep2.restoreClause n b.guards <;>
    cases YasuharaUniformStep5.restoreBody n b.body <;> rfl

theorem restoreBranch_encode {n : ℕ} (b : Yasuhara.Step5.Branch n) :
    restoreBranch n (YasuharaUniformStep5.branchCode b) = some b := by
  simp only [restoreBranch,YasuharaUniformStep5.branchCode,YasuharaUniformStep2.restoreClause_encode,
    YasuharaUniformStep5.restoreBody_encode,YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreBranch_sound (n : ℕ) (r : YasuharaUniformStep5.Branch) (b : Yasuhara.Step5.Branch n)
    (h : restoreBranch n r = some b) : YasuharaUniformStep5.branchCode b = r := by
  cases hg : YasuharaUniformStep2.restoreClause n r.guards with
  | none => simp [restoreBranch,hg,YasuharaUniformStep4.both] at h
  | some gs =>
    cases hb : YasuharaUniformStep5.restoreBody n r.body with
    | none => simp [restoreBranch,hg,hb,YasuharaUniformStep4.both] at h
    | some body =>
      have he : (⟨gs,body⟩ : Yasuhara.Step5.Branch n) = b := by
        simpa [restoreBranch,hg,hb,YasuharaUniformStep4.both] using h
      have hgs : gs.map YasuharaUniformLiterals.positiveCode = r.guards :=
        YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) _ _ hg
      rw [← he]
      simp only [YasuharaUniformStep5.branchCode,hgs,YasuharaUniformStep5.restoreBody_sound n r.body body hb]

def validatePending (n : ℕ) := YasuharaUniformStep2.restoreList (validateBranch n)
def restorePending (n : ℕ) := YasuharaUniformStep2.restoreList (restoreBranch n)

theorem validatePending_primrec : Primrec₂ validatePending :=
  YasuharaUniformStep3.restoreList_primrec _ validateBranch_primrec

theorem validatePending_restore (n : ℕ) (bs : List YasuharaUniformStep5.Branch) :
    validatePending n bs = (restorePending n bs).map (List.map YasuharaUniformStep5.branchCode) := by
  unfold validatePending
  rw [show validateBranch n = (fun b => (restoreBranch n b).map YasuharaUniformStep5.branchCode)
    from funext (validateBranch_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ bs

theorem restorePending_encode {n : ℕ} (bs : List (Yasuhara.Step5.Branch n)) :
    restorePending n (bs.map YasuharaUniformStep5.branchCode) = some bs :=
  YasuharaUniformStep2.restoreList_encode _ _ restoreBranch_encode bs

theorem restorePending_sound (n : ℕ) (r : List YasuharaUniformStep5.Branch) (bs : List (Yasuhara.Step5.Branch n))
    (h : restorePending n r = some bs) : bs.map YasuharaUniformStep5.branchCode = r :=
  YasuharaUniformStep2.restoreList_sound _ _ (restoreBranch_sound n) r bs h

def validateIndependent (n : ℕ) := YasuharaUniformStep2.restoreList (YasuharaUniformStep4.validateGuards n)
def restoreIndependent (n : ℕ) := YasuharaUniformStep2.restoreList (YasuharaUniformStep2.restoreClause n)

theorem validateIndependent_primrec : Primrec₂ validateIndependent :=
  YasuharaUniformStep3.restoreList_primrec _ YasuharaUniformStep4.validateGuards_primrec

theorem validateIndependent_restore (n : ℕ) (d : YasuharaUniformLiterals.DNFCode) :
    validateIndependent n d = (restoreIndependent n d).map YasuharaUniformLiterals.dnfCode := by
  unfold validateIndependent
  rw [show YasuharaUniformStep4.validateGuards n =
    (fun gs => (YasuharaUniformStep2.restoreClause n gs).map (List.map YasuharaUniformLiterals.positiveCode))
    from funext (YasuharaUniformStep4.validateGuards_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ d

theorem restoreIndependent_encode {n : ℕ} (d : Yasuhara.DNF n) :
    restoreIndependent n (YasuharaUniformLiterals.dnfCode d) = some d :=
  YasuharaUniformStep2.restoreList_encode _ _ YasuharaUniformStep2.restoreClause_encode d

theorem restoreIndependent_sound (n : ℕ) (r : YasuharaUniformLiterals.DNFCode) (d : Yasuhara.DNF n)
    (h : restoreIndependent n r = some d) : YasuharaUniformLiterals.dnfCode d = r :=
  YasuharaUniformStep2.restoreList_sound _ _
    (fun gs ts ht => YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) gs ts ht) r d h

def validateOutput (n : ℕ) (o : YasuharaUniformStep5.Output) : Option YasuharaUniformStep5.Output :=
  (YasuharaUniformStep4.both (validatePending n o.pending) (validateIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

def restoreOutput (n : ℕ) (o : YasuharaUniformStep5.Output) : Option (Yasuhara.Step5.Output n) :=
  (YasuharaUniformStep4.both (restorePending n o.pending) (restoreIndependent n o.independent)).map
    (fun p => ⟨p.1,p.2⟩)

theorem validateOutput_primrec : Primrec₂ validateOutput :=
  (Primrec.option_map₁ YasuharaUniformStep5.output_fromFields_primrec).comp
    (YasuharaUniformStep4.both_primrec.comp
      (validatePending_primrec.comp Primrec.fst (YasuharaUniformStep5.output_pending_primrec.comp Primrec.snd))
      (validateIndependent_primrec.comp Primrec.fst (YasuharaUniformStep5.output_independent_primrec.comp Primrec.snd)))

theorem validateOutput_restore (n : ℕ) (o : YasuharaUniformStep5.Output) :
    validateOutput n o = (restoreOutput n o).map YasuharaUniformStep5.outputCode := by
  unfold validateOutput restoreOutput
  rw [validatePending_restore,validateIndependent_restore]
  cases restorePending n o.pending <;> cases restoreIndependent n o.independent <;> rfl

theorem restoreOutput_encode {n : ℕ} (o : Yasuhara.Step5.Output n) :
    restoreOutput n (YasuharaUniformStep5.outputCode o) = some o := by
  simp only [restoreOutput,YasuharaUniformStep5.outputCode,restorePending_encode,restoreIndependent_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreOutput_sound (n : ℕ) (r : YasuharaUniformStep5.Output) (o : Yasuhara.Step5.Output n)
    (h : restoreOutput n r = some o) : YasuharaUniformStep5.outputCode o = r := by
  cases hp : restorePending n r.pending with
  | none => simp [restoreOutput,hp,YasuharaUniformStep4.both] at h
  | some bs =>
    cases hi : restoreIndependent n r.independent with
    | none => simp [restoreOutput,hp,hi,YasuharaUniformStep4.both] at h
    | some d =>
      have he : (⟨bs,d⟩ : Yasuhara.Step5.Output n) = o := by
        simpa [restoreOutput,hp,hi,YasuharaUniformStep4.both] using h
      rw [← he]
      simp only [YasuharaUniformStep5.outputCode,restorePending_sound n r.pending bs hp,
        restoreIndependent_sound n r.independent d hi]

def outputRun (n : ℕ) (d : YasuharaUniformStep5.Output) : Option Output := (validateOutput n d).map step6

theorem outputRun_primrec : Primrec₂ outputRun :=
  (Primrec.option_map₁ step6_primrec).comp validateOutput_primrec

theorem outputRun_correct (n : ℕ) (d : YasuharaUniformStep5.Output) :
    outputRun n d = (restoreOutput n d).map (fun e => outputCode (Yasuhara.Step6.step6 e)) := by
  unfold outputRun
  rw [validateOutput_restore]
  simp only [Option.map_map,Function.comp_def,step6_exact]

theorem outputRun_encode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    outputRun n (YasuharaUniformStep5.outputCode d) = some (outputCode (Yasuhara.Step6.step6 d)) := by
  rw [outputRun_correct,restoreOutput_encode]; rfl
/-- Canonical raw fields use exactly the existing Step 5 Output code. -/
def canonicalOutput (code : ℕ) : Option YasuharaUniformStep5.Output :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalOutput_primrec : Primrec canonicalOutput := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep5.Output) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalOutput_encode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    canonicalOutput (YasuharaStep5Computability.packOutput d) = some (YasuharaUniformStep5.outputCode d) := by
  rw [← YasuharaUniformStep5.outputCode_encode]
  simp [canonicalOutput,Encodable.encodek]

theorem canonicalOutput_sound (code : ℕ) (d : YasuharaUniformStep5.Output)
    (h : canonicalOutput code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep5.Output) code with
  | none => simp [canonicalOutput,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalOutput,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalOutput,hd,he] at h

def step6Number (n code : ℕ) : Option ℕ :=
  (canonicalOutput code).bind (fun d => (outputRun n d).map Encodable.encode)

theorem step6Number_primrec : Primrec₂ step6Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep5.Output) =>
      (outputRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (outputRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalOutput_primrec.comp Primrec.snd) hs

theorem step6Number_computable : Computable₂ step6Number := step6Number_primrec.to_comp

theorem step6Number_encode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    step6Number n (YasuharaStep5Computability.packOutput d) =
      some (YasuharaStep6Computability.packOutput (Yasuhara.Step6.step6 d)) := by
  simp [step6Number,canonicalOutput_encode,outputRun_encode,outputCode_encode]

theorem step6Number_decode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    (step6Number n (YasuharaStep5Computability.packOutput d)).bind (YasuharaStep6Computability.unpackOutput n) =
      some (Yasuhara.Step6.step6 d) := by
  rw [step6Number_encode]
  exact YasuharaStep6Computability.unpack_packOutput _

theorem step6Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step5.Output n) :
    step6Number n (YasuharaStep5Computability.packOutput d) =
      YasuharaStep6Computability.step6Number n (YasuharaStep5Computability.packOutput d) := by
  rw [step6Number_encode,YasuharaStep6Computability.step6Number_encode]

theorem step6Number_sound (n code out : ℕ) (h : step6Number n code = some out) :
    ∃ d : Yasuhara.Step5.Output n, YasuharaStep5Computability.packOutput d = code ∧
      out = YasuharaStep6Computability.packOutput (Yasuhara.Step6.step6 d) := by
  cases hc : canonicalOutput code with
  | none => simp [step6Number,hc] at h
  | some raw =>
    have hr : (outputRun n raw).map Encodable.encode = some out := by simpa [step6Number,hc] using h
    rw [outputRun_correct] at hr
    cases hd : restoreOutput n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step6.step6 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep5.outputCode_encode,restoreOutput_sound n raw d hd]
        exact canonicalOutput_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step6Number_accepts_iff (n code : ℕ) :
    (∃ out, step6Number n code = some out) ↔ ∃ d : Yasuhara.Step5.Output n, YasuharaStep5Computability.packOutput d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step6Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step6Number_encode d⟩

theorem step6Number_reject (n code : ℕ) (h : YasuharaStep5Computability.unpackOutput n code = none) :
    step6Number n code = none := by
  cases hs : step6Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step6Number_sound n code out hs
    rw [← hd,YasuharaStep5Computability.unpack_packOutput] at h
    cases h

/-- Uniform pipeline composition, including all rejection paths. -/
def firstSixNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep5.firstFiveNumber n code).bind (step6Number n)

theorem firstSixNumber_primrec : Primrec₂ firstSixNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step6Number p.1 d) :=
    step6Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep5.firstFiveNumber_primrec hs

theorem firstSixNumber_computable : Computable₂ firstSixNumber := firstSixNumber_primrec.to_comp

theorem firstSixNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep5.firstFiveNumber n code).bind (step6Number n) = firstSixNumber n code := rfl

theorem firstSixNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstSixNumber n (Encodable.encode q) =
      some (YasuharaStep6Computability.packOutput (Yasuhara.Step6.firstSix q)) := by
  unfold firstSixNumber
  rw [YasuharaUniformStep5.firstFiveNumber_encode]
  exact step6Number_encode (Yasuhara.Step5.firstFive q)

theorem firstSixNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstSixNumber n (Encodable.encode q)).bind (YasuharaStep6Computability.unpackOutput n) =
      some (Yasuhara.Step6.firstSix q) := by
  rw [firstSixNumber_encode]
  exact YasuharaStep6Computability.unpack_packOutput _

theorem firstSixNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstSixNumber n (Encodable.encode q) = YasuharaStep6Computability.firstSixNumber n (Encodable.encode q) := by
  rw [firstSixNumber_encode,YasuharaStep6Computability.firstSixNumber_encode]

theorem firstSixNumber_sound (n code out : ℕ) (h : firstSixNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep6Computability.packOutput (Yasuhara.Step6.firstSix q) := by
  cases hs : YasuharaUniformStep5.firstFiveNumber n code with
  | none => simp [firstSixNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep5.firstFiveNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstSixNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstSixNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstSixNumber n code = none := by
  unfold firstSixNumber
  rw [YasuharaUniformStep5.firstFiveNumber_reject n code h]; rfl

theorem step6Number_semantics (n code out : ℕ) (h : step6Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step5.Output n, ∃ o : Yasuhara.Step6.Output n,
      YasuharaStep5Computability.unpackOutput n code = some d ∧
      YasuharaStep6Computability.unpackOutput n out = some o ∧
      o.toStep5.WellFormed ∧ (o.eval ρ ↔ d.eval ρ) := by
  obtain ⟨d,hd,ho⟩ := step6Number_sound n code out h
  refine ⟨d,Yasuhara.Step6.step6 d,?_,?_,Yasuhara.Step6.Output.full_shape _,Yasuhara.Step6.step6_correct d ρ⟩
  · rw [← hd]; exact YasuharaStep5Computability.unpack_packOutput _
  · rw [ho]; exact YasuharaStep6Computability.unpack_packOutput _

theorem firstSixNumber_semantics (n code out : ℕ) (h : firstSixNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step6.Output n,
      Encodable.decode code = some q ∧ YasuharaStep6Computability.unpackOutput n out = some o ∧
      o.toStep5.WellFormed ∧ o.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstSixNumber_sound n code out h
  refine ⟨q,Yasuhara.Step6.firstSix q,?_,?_,Yasuhara.Step6.firstSix_full_shape q,
    Yasuhara.Step6.firstSix_bounded q,Yasuhara.Step6.firstSix_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep6Computability.unpack_packOutput _

theorem firstSixNumber_render_semantics (n code out : ℕ) (h : firstSixNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step6.Output n,
      Encodable.decode code = some q ∧ YasuharaStep6Computability.unpackOutput n out = some o ∧
      ((Yasuhara.Step6.render o).eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧
      (Yasuhara.Step6.render o).quantifierCount = o.pending.length := by
  obtain ⟨q,hq,ho⟩ := firstSixNumber_sound n code out h
  refine ⟨q,Yasuhara.Step6.firstSix q,?_,?_,Yasuhara.Step6.firstSix_render_correct q ρ,
    Yasuhara.Step6.render_quantifiers _⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep6Computability.unpack_packOutput _

theorem empty_body_regression :
    normalize ⟨1,by decide,[Encoding.Token.zero],none,none,none⟩ = .discharged [[]] := rfl

theorem impossible_congruence_regression :
    testCongruence ⟨2,by decide,4,by decide,1⟩ = [] := by
  rw [testCongruence_exact 0,Yasuhara.Step6.impossible_congruence]
  rfl

theorem modulus_one_regression :
    testCongruence ⟨1,by decide,1,by decide,0⟩ = [[]] := by
  rw [testCongruence_exact 0,Yasuhara.Step6.modulus_one]
  rfl

theorem shifted_upper_regression (r u : TermTokens) (c : Yasuhara.Step3.Constraint) :
    normalize ⟨2,by decide,r,some u,none,some c⟩ =
      .pending ⟨2,by decide,YasuharaUniformLiterals.succCode r,YasuharaUniformLiterals.succCode u,
        [Encoding.Token.zero],c⟩ := rfl

theorem image_core_regression (r u l : TermTokens) :
    normalize ⟨2,by decide,r,some u,some l,none⟩ =
      .pending ⟨1,by decide,r,u,l,⟨1,by decide,2,by decide,0⟩⟩ := rfl

theorem unit_interval_regression (r u l : TermTokens) :
    normalize ⟨1,by decide,r,some u,some l,none⟩ =
      .discharged [[YasuharaUniformStep4.positiveLt (YasuharaUniformLiterals.succCode l) u,
        YasuharaUniformStep4.positiveLt r u]] := rfl

theorem attach_discharge_guards (gs : List YasuharaUniformLiterals.PositiveCode) (d : YasuharaUniformLiterals.DNFCode) :
    (attach gs (.discharged d)).independent = d.map (fun hs => gs ++ hs) := rfl

theorem attach_pending_guards (gs : List YasuharaUniformLiterals.PositiveCode) (c : Core) :
    (attach gs (.pending c)).pending = [⟨gs,c⟩] := rfl

theorem independent_order_regression (gs hs : List YasuharaUniformLiterals.PositiveCode) :
    step6 ⟨[⟨gs,⟨1,by decide,[Encoding.Token.zero],none,none,none⟩⟩],[hs]⟩ = ⟨[],[gs,hs]⟩ := by
  simp [step6,processBranches,processBranch,normalize,attach,Output.merge]

theorem processBranches_append (a b : List YasuharaUniformStep5.Branch) :
    processBranches (a ++ b) = Output.merge (processBranches a) (processBranches b) := by
  induction a with
  | nil => simp [processBranches,Output.merge]
  | cons x xs ih =>
    simp only [List.cons_append,processBranches,ih,Output.merge,List.append_assoc]

theorem duplicate_branches_regression (bs : List YasuharaUniformStep5.Branch) :
    processBranches (bs ++ bs) = Output.merge (processBranches bs) (processBranches bs) :=
  processBranches_append bs bs

theorem empty_output_regression (n : ℕ) :
    (step6Number n (YasuharaStep5Computability.packOutput (⟨[],[]⟩ : Yasuhara.Step5.Output n))).bind
      (YasuharaStep6Computability.unpackOutput n) = some ⟨[],[]⟩ := by
  rw [step6Number_decode]; rfl

theorem true_scope_zero_regression :
    (firstSixNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep6Computability.unpackOutput 0) =
      some ⟨[],[[]]⟩ := by
  rw [firstSixNumber_decode]; rfl

theorem false_scope_zero_regression :
    (firstSixNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaStep6Computability.unpackOutput 0) =
      some ⟨[],[]⟩ := by
  rw [firstSixNumber_decode]; rfl

theorem malformed_branch_rejected (n : ℕ) (b : YasuharaUniformStep5.Branch)
    (h : decodeTerm n b.body.residual = none) : validateBranch n b = none := by
  unfold validateBranch
  rw [YasuharaUniformStep5.malformed_residual_rejected n b.body h]
  simp [YasuharaUniformStep4.both]

theorem discharged_scope_zero_rejected :
    validateBranch 0 ⟨[],⟨1,by decide,[Encoding.Token.var,Encoding.Token.indexEnd],none,none,none⟩⟩ = none := by
  apply malformed_branch_rejected
  rfl

theorem canonicalOutput_reject (code : ℕ) (r : YasuharaUniformStep5.Output)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalOutput code = none := by
  simp [canonicalOutput,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep6
