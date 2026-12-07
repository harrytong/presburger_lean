module

public import YasuharaUniformStep4
public import YasuharaStep5Computability

/-!
Scope-uniform Step 5 preserves the original structural stable partition.
Validate all scoped fields before partitioning; guards stay with their branch.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep5

structure Body where
  coefficient : ℕ
  positive : 0 < coefficient
  residual : TermTokens
  upper : Option TermTokens
  lower : Option TermTokens
  congruence : Option Yasuhara.Step3.Constraint

structure Branch where
  guards : List YasuharaUniformLiterals.PositiveCode
  body : Body

structure Output where
  pending : List Branch
  independent : YasuharaUniformLiterals.DNFCode

def Body.ofClause (c : YasuharaUniformStep4.Clause) : Body :=
  ⟨c.coefficient,c.positive,c.residual,c.upper,c.lower,c.congruence⟩

def Body.toStep4 (b : Body) : YasuharaUniformStep4.Clause :=
  ⟨[],b.coefficient,b.positive,b.residual,b.upper,b.lower,b.congruence⟩

def Body.hasConstraints (b : Body) : Bool :=
  match b.upper,b.lower,b.congruence with
  | none,none,none => false
  | _,_,_ => true

def Branch.ofClause (c : YasuharaUniformStep4.Clause) : Branch := ⟨c.guards,Body.ofClause c⟩

def pendingOf (c : YasuharaUniformStep4.Clause) : Option Branch :=
  if (Body.ofClause c).hasConstraints then some (Branch.ofClause c) else none

def independentOf (c : YasuharaUniformStep4.Clause) : Option (List YasuharaUniformLiterals.PositiveCode) :=
  if (Body.ofClause c).hasConstraints then none else some c.guards

def step5 (d : YasuharaUniformStep4.DNF) : Output :=
  ⟨d.filterMap pendingOf,d.filterMap independentOf⟩

abbrev BodyFields := PositiveCoefficient × TermTokens × Option (TermTokens) ×
  Option (TermTokens) × Option Yasuhara.Step3.Constraint

def bodyEquiv : Body ≃ BodyFields  where
  toFun b := (⟨b.coefficient, b.positive⟩, b.residual, b.upper, b.lower, b.congruence)
  invFun p := ⟨p.1.val, p.1.property, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, r, u, l, c⟩; rfl

instance bodyPrimcodable : Primcodable (Body) :=
  Primcodable.ofEquiv (BodyFields ) (bodyEquiv )

theorem body_fields_primrec : Primrec (bodyEquiv ) := Primrec.of_equiv

theorem body_fromFields_primrec : Primrec (bodyEquiv ).symm := Primrec.of_equiv_symm

theorem body_upper_primrec : Primrec (@Body.upper ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec )))

theorem body_lower_primrec : Primrec (@Body.lower ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec ))))

theorem body_congruence_primrec : Primrec (@Body.congruence ) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (body_fields_primrec ))))

theorem body_ofClause_primrec : Primrec (@Body.ofClause ) :=
  (body_fromFields_primrec ).comp (Primrec.snd.comp (YasuharaUniformStep4.clause_fields_primrec ))

theorem body_toStep4_primrec : Primrec (@Body.toStep4 ) :=
  (YasuharaUniformStep4.clause_fromFields_primrec ).comp ((Primrec.const ([] : List (YasuharaUniformLiterals.PositiveCode))).pair
    (body_fields_primrec ))

def presenceData (b : Body) : Bool :=
  if YasuharaStep5Computability.optionPresent b.upper then true else
    if YasuharaStep5Computability.optionPresent b.lower then true else YasuharaStep5Computability.optionPresent b.congruence

theorem presenceData_eq (b : Body) : presenceData  b = b.hasConstraints := by
  rcases b with ⟨k, hk, r, u, l, c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem presenceData_primrec : Primrec (presenceData ) :=
  Primrec.ite (Primrec.eq.comp (YasuharaStep5Computability.optionPresent_primrec.comp (body_upper_primrec )) (Primrec.const true))
    (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp (YasuharaStep5Computability.optionPresent_primrec.comp (body_lower_primrec )) (Primrec.const true))
      (Primrec.const true) (YasuharaStep5Computability.optionPresent_primrec.comp (body_congruence_primrec )))

theorem hasConstraints_primrec : Primrec (@Body.hasConstraints ) :=
  Primrec.of_eq (presenceData_primrec ) (presenceData_eq )

abbrev BranchFields := List (YasuharaUniformLiterals.PositiveCode) × Body

def branchEquiv : Branch ≃ BranchFields  where
  toFun b := (b.guards, b.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

instance branchPrimcodable : Primcodable (Branch) :=
  Primcodable.ofEquiv (BranchFields ) (branchEquiv )

theorem branch_fields_primrec : Primrec (branchEquiv ) := Primrec.of_equiv

theorem branch_fromFields_primrec : Primrec (branchEquiv ).symm := Primrec.of_equiv_symm

theorem branch_ofClause_primrec : Primrec (@Branch.ofClause ) :=
  (branch_fromFields_primrec ).comp ((Primrec.fst.comp (YasuharaUniformStep4.clause_fields_primrec )).pair
    (body_ofClause_primrec ))

abbrev OutputFields := List (Branch) × YasuharaUniformLiterals.DNFCode

def outputEquiv : Output ≃ OutputFields  where
  toFun o := (o.pending, o.independent)
  invFun p := ⟨p.1, p.2⟩
  left_inv o := by cases o; rfl
  right_inv p := by cases p; rfl

instance outputPrimcodable : Primcodable (Output) :=
  Primcodable.ofEquiv (OutputFields ) (outputEquiv )

theorem output_fields_primrec : Primrec (outputEquiv ) := Primrec.of_equiv

theorem output_fromFields_primrec : Primrec (outputEquiv ).symm := Primrec.of_equiv_symm

theorem output_pending_primrec : Primrec (@Output.pending ) :=
  Primrec.fst.comp (output_fields_primrec )

theorem output_independent_primrec : Primrec (@Output.independent ) :=
  Primrec.snd.comp (output_fields_primrec )

theorem pendingOf_primrec : Primrec (@pendingOf ) :=
  Primrec.ite (Primrec.eq.comp ((hasConstraints_primrec ).comp (body_ofClause_primrec ))
    (Primrec.const true)) (Primrec.option_some.comp (branch_ofClause_primrec ))
    (Primrec.const (none : Option (Branch)))

theorem independentOf_primrec : Primrec (@independentOf ) :=
  Primrec.ite (Primrec.eq.comp ((hasConstraints_primrec ).comp (body_ofClause_primrec ))
    (Primrec.const true)) (Primrec.const (none : Option (List YasuharaUniformLiterals.PositiveCode)))
    (Primrec.option_some.comp (Primrec.fst.comp (YasuharaUniformStep4.clause_fields_primrec )))

theorem step5_primrec : Primrec (@step5 ) :=
  (output_fromFields_primrec ).comp
    ((YasuharaStep5Computability.filterMap_primrec _ (pendingOf_primrec )).pair (YasuharaStep5Computability.filterMap_primrec _ (independentOf_primrec )))

def bodyCode {n : ℕ} (b : Yasuhara.Step5.Body n) : Body :=
  ⟨b.coefficient,b.positive,Encoding.encodeTerm b.residual,b.upper.map Encoding.encodeTerm,
    b.lower.map Encoding.encodeTerm,b.congruence⟩

def branchCode {n : ℕ} (b : Yasuhara.Step5.Branch n) : Branch :=
  ⟨b.guards.map YasuharaUniformLiterals.positiveCode,bodyCode b.body⟩

def outputCode {n : ℕ} (o : Yasuhara.Step5.Output n) : Output :=
  ⟨o.pending.map branchCode,YasuharaUniformLiterals.dnfCode o.independent⟩

theorem bodyCode_encode {n : ℕ} (b : Yasuhara.Step5.Body n) :
    Encodable.encode (bodyCode b) = Encodable.encode b := by
  change Nat.pair (Encodable.encode (⟨b.coefficient,b.positive⟩ : PositiveCoefficient))
    (Nat.pair (Encodable.encode (Encoding.encodeTerm b.residual))
      (Nat.pair (Encodable.encode (b.upper.map Encoding.encodeTerm))
        (Nat.pair (Encodable.encode (b.lower.map Encoding.encodeTerm)) (Encodable.encode b.congruence)))) = _
  rw [YasuharaUniformStep4.optionTerm_encode,YasuharaUniformStep4.optionTerm_encode]
  rfl

theorem branchCode_encode {n : ℕ} (b : Yasuhara.Step5.Branch n) :
    Encodable.encode (branchCode b) = Encodable.encode b := by
  change Nat.pair (Encodable.encode (b.guards.map YasuharaUniformLiterals.positiveCode))
    (Encodable.encode (bodyCode b.body)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ YasuharaUniformLiterals.positiveCode_encode,bodyCode_encode]
  rfl

theorem outputCode_encode {n : ℕ} (o : Yasuhara.Step5.Output n) :
    Encodable.encode (outputCode o) = YasuharaStep5Computability.packOutput o := by
  change Nat.pair (Encodable.encode (o.pending.map branchCode))
    (Encodable.encode (YasuharaUniformLiterals.dnfCode o.independent)) = _
  rw [YasuharaUniformLiterals.listCode_encode _ branchCode_encode,YasuharaUniformLiterals.dnfCode_encode]
  rfl

theorem body_ofClause_exact {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    Body.ofClause (YasuharaUniformStep4.clauseCode c) = bodyCode (Yasuhara.Step5.Body.ofClause c) := rfl

theorem body_toStep4_exact {n : ℕ} (b : Yasuhara.Step5.Body n) :
    (bodyCode b).toStep4 = YasuharaUniformStep4.clauseCode b.toStep4 := rfl

theorem hasConstraints_exact {n : ℕ} (b : Yasuhara.Step5.Body n) :
    (bodyCode b).hasConstraints = b.hasConstraints := by
  rcases b with ⟨k,hk,r,u,l,c⟩
  cases u <;> cases l <;> cases c <;> rfl

theorem branch_ofClause_exact {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    Branch.ofClause (YasuharaUniformStep4.clauseCode c) = branchCode (Yasuhara.Step5.Branch.ofClause c) := rfl

theorem pendingOf_exact {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    pendingOf (YasuharaUniformStep4.clauseCode c) = (Yasuhara.Step5.pendingOf c).map branchCode := by
  unfold pendingOf Yasuhara.Step5.pendingOf
  rw [body_ofClause_exact,hasConstraints_exact,branch_ofClause_exact]
  cases (Yasuhara.Step5.Body.ofClause c).hasConstraints <;> rfl

theorem independentOf_exact {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    independentOf (YasuharaUniformStep4.clauseCode c) =
      (Yasuhara.Step5.independentOf c).map (List.map YasuharaUniformLiterals.positiveCode) := by
  unfold independentOf Yasuhara.Step5.independentOf
  rw [body_ofClause_exact,hasConstraints_exact]
  cases (Yasuhara.Step5.Body.ofClause c).hasConstraints <;> rfl

theorem filterMap_exact {α β γ δ : Type} (f : α → β) (g : β → Option γ)
    (h : α → Option δ) (k : δ → γ) (he : ∀ a, g (f a) = (h a).map k) (xs : List α) :
    (xs.map f).filterMap g = (xs.filterMap h).map k := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.filterMap_cons,he]
    cases h a <;> simp [ih]

theorem step5_exact {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    step5 (YasuharaUniformStep4.outputCode d) = outputCode (Yasuhara.Step5.step5 d) := by
  unfold step5 outputCode Yasuhara.Step5.step5 YasuharaUniformStep4.outputCode
  rw [filterMap_exact _ _ _ _ pendingOf_exact,filterMap_exact _ _ _ _ independentOf_exact]
  rfl

/-- Absent bounds succeed as absent bounds; malformed present bounds fail. -/
def validateOptionalTerm (n : ℕ) (t : Option TermTokens) : Option (Option TermTokens) :=
  t.casesOn (some none) (fun ts => (termCanonicalDecodeTokens n ts).map some)

def restoreOptionalTerm (n : ℕ) (t : Option TermTokens) : Option (Option (Term n)) :=
  t.casesOn (some none) (fun ts => (decodeTerm n ts).map some)

theorem validateOptionalTerm_primrec : Primrec₂ validateOptionalTerm := by
  have hs : Primrec₂ (fun (p : ℕ × Option TermTokens) (ts : TermTokens) =>
      (termCanonicalDecodeTokens p.1 ts).map some) :=
    (Primrec.option_map₁ Primrec.option_some).comp
      (termCanonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_casesOn Primrec.snd (Primrec.const (some none)) hs

theorem validateOptionalTerm_restore (n : ℕ) (t : Option TermTokens) :
    validateOptionalTerm n t = (restoreOptionalTerm n t).map (Option.map Encoding.encodeTerm) := by
  cases t with
  | none => rfl
  | some ts =>
    change (termCanonicalDecodeTokens n ts).map some =
      ((decodeTerm n ts).map some).map (Option.map Encoding.encodeTerm)
    rw [termCanonicalDecodeTokens_eq_decode]
    cases decodeTerm n ts <;> rfl

theorem restoreOptionalTerm_encode {n : ℕ} (t : Option (Term n)) :
    restoreOptionalTerm n (t.map Encoding.encodeTerm) = some t := by
  cases t <;> simp [restoreOptionalTerm,decodeTerm_encode]

theorem restoreOptionalTerm_sound (n : ℕ) (r : Option TermTokens) (t : Option (Term n))
    (h : restoreOptionalTerm n r = some t) : t.map Encoding.encodeTerm = r := by
  cases r with
  | none =>
    have ht : (none : Option (Term n)) = t := Option.some.inj h
    rw [← ht]; rfl
  | some ts =>
    cases hd : decodeTerm n ts with
    | none => simp [restoreOptionalTerm,hd] at h
    | some s =>
      have ht : some s = t := by simpa [restoreOptionalTerm,hd] using h
      rw [← ht]
      exact congrArg (fun ts : TermTokens => some ts) (decodeTerm_sound n ts s hd)

def validateBody (n : ℕ) (b : Body) : Option Body :=
  (YasuharaUniformStep4.both (termCanonicalDecodeTokens n b.residual)
    (YasuharaUniformStep4.both (validateOptionalTerm n b.upper) (validateOptionalTerm n b.lower))).map
      (fun p => ⟨b.coefficient,b.positive,p.1,p.2.1,p.2.2,b.congruence⟩)

def restoreBody (n : ℕ) (b : Body) : Option (Yasuhara.Step5.Body n) :=
  (YasuharaUniformStep4.both (decodeTerm n b.residual)
    (YasuharaUniformStep4.both (restoreOptionalTerm n b.upper) (restoreOptionalTerm n b.lower))).map
      (fun p => ⟨b.coefficient,b.positive,p.1,p.2.1,p.2.2,b.congruence⟩)

theorem validateBody_primrec : Primrec₂ validateBody := by
  have hf := body_fields_primrec.comp (Primrec.snd : Primrec (fun p : ℕ × Body => p.2))
  have hr := termCanonicalDecodeTokens_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp hf))
  have hu := validateOptionalTerm_primrec.comp Primrec.fst (body_upper_primrec.comp Primrec.snd)
  have hl := validateOptionalTerm_primrec.comp Primrec.fst (body_lower_primrec.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : ℕ × Body) (r : TermTokens × Option TermTokens × Option TermTokens) =>
      (⟨p.2.coefficient,p.2.positive,r.1,r.2.1,r.2.2,p.2.congruence⟩ : Body)) :=
    body_fromFields_primrec.comp
      ((Primrec.fst.comp (body_fields_primrec.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.fst.comp Primrec.snd).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
              (body_congruence_primrec.comp (Primrec.snd.comp Primrec.fst))))))
  exact Primrec.option_map (YasuharaUniformStep4.both_primrec.comp hr
    (YasuharaUniformStep4.both_primrec.comp hu hl)) hs

theorem validateBody_restore (n : ℕ) (b : Body) :
    validateBody n b = (restoreBody n b).map bodyCode := by
  unfold validateBody restoreBody
  rw [termCanonicalDecodeTokens_eq_decode,validateOptionalTerm_restore,validateOptionalTerm_restore]
  cases decodeTerm n b.residual <;> cases restoreOptionalTerm n b.upper <;>
    cases restoreOptionalTerm n b.lower <;> rfl

theorem restoreBody_encode {n : ℕ} (b : Yasuhara.Step5.Body n) :
    restoreBody n (bodyCode b) = some b := by
  simp only [restoreBody,bodyCode,decodeTerm_encode,restoreOptionalTerm_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]

theorem restoreBody_sound (n : ℕ) (r : Body) (b : Yasuhara.Step5.Body n)
    (h : restoreBody n r = some b) : bodyCode b = r := by
  cases ht : decodeTerm n r.residual with
  | none => simp [restoreBody,ht,YasuharaUniformStep4.both] at h
  | some t =>
    cases hu : restoreOptionalTerm n r.upper with
    | none => simp [restoreBody,ht,hu,YasuharaUniformStep4.both] at h
    | some u =>
      cases hl : restoreOptionalTerm n r.lower with
      | none => simp [restoreBody,ht,hu,hl,YasuharaUniformStep4.both] at h
      | some l =>
        have he : (⟨r.coefficient,r.positive,t,u,l,r.congruence⟩ : Yasuhara.Step5.Body n) = b := by
          simpa [restoreBody,ht,hu,hl,YasuharaUniformStep4.both] using h
        rw [← he]
        simp only [bodyCode,decodeTerm_sound n r.residual t ht,
          restoreOptionalTerm_sound n r.upper u hu,restoreOptionalTerm_sound n r.lower l hl]

def attach (gs : List YasuharaUniformLiterals.PositiveCode) (b : Body) : YasuharaUniformStep4.Clause :=
  ⟨gs,b.coefficient,b.positive,b.residual,b.upper,b.lower,b.congruence⟩

theorem attach_primrec : Primrec₂ attach :=
  YasuharaUniformStep4.clause_fromFields_primrec.comp (Primrec.fst.pair (body_fields_primrec.comp Primrec.snd))

def validateClause (n : ℕ) (c : YasuharaUniformStep4.Clause) : Option YasuharaUniformStep4.Clause :=
  (YasuharaUniformStep4.both (YasuharaUniformStep4.validateGuards n c.guards)
    (validateBody n (Body.ofClause c))).map (fun p => attach p.1 p.2)

def restoreClause (n : ℕ) (c : YasuharaUniformStep4.Clause) : Option (Yasuhara.Step4.Clause n) :=
  (YasuharaUniformStep4.both (YasuharaUniformStep2.restoreClause n c.guards)
    (restoreBody n (Body.ofClause c))).map
      (fun p => ⟨p.1,p.2.coefficient,p.2.positive,p.2.residual,p.2.upper,p.2.lower,p.2.congruence⟩)

theorem validateClause_primrec : Primrec₂ validateClause := by
  have hm : Primrec (fun p : List YasuharaUniformLiterals.PositiveCode × Body => attach p.1 p.2) :=
    attach_primrec
  exact (Primrec.option_map₁ hm).comp
    (YasuharaUniformStep4.both_primrec.comp
      (YasuharaUniformStep4.validateGuards_primrec.comp Primrec.fst
        (Primrec.fst.comp (YasuharaUniformStep4.clause_fields_primrec.comp Primrec.snd)))
      (validateBody_primrec.comp Primrec.fst (body_ofClause_primrec.comp Primrec.snd)))

theorem validateClause_restore (n : ℕ) (c : YasuharaUniformStep4.Clause) :
    validateClause n c = (restoreClause n c).map YasuharaUniformStep4.clauseCode := by
  unfold validateClause restoreClause
  rw [YasuharaUniformStep4.validateGuards_restore,validateBody_restore]
  cases YasuharaUniformStep2.restoreClause n c.guards <;> cases restoreBody n (Body.ofClause c) <;> rfl

theorem restoreClause_encode {n : ℕ} (c : Yasuhara.Step4.Clause n) :
    restoreClause n (YasuharaUniformStep4.clauseCode c) = some c := by
  unfold restoreClause
  rw [body_ofClause_exact,restoreBody_encode]
  simp only [YasuharaUniformStep4.clauseCode,YasuharaUniformStep2.restoreClause_encode,
    YasuharaUniformStep4.both,Option.bind_some,Option.map_some]
  rfl

theorem restoreClause_sound (n : ℕ) (r : YasuharaUniformStep4.Clause) (c : Yasuhara.Step4.Clause n)
    (h : restoreClause n r = some c) : YasuharaUniformStep4.clauseCode c = r := by
  cases hg : YasuharaUniformStep2.restoreClause n r.guards with
  | none => simp [restoreClause,hg,YasuharaUniformStep4.both] at h
  | some gs =>
    cases hb : restoreBody n (Body.ofClause r) with
    | none => simp [restoreClause,hg,hb,YasuharaUniformStep4.both] at h
    | some b =>
      have he : (⟨gs,b.coefficient,b.positive,b.residual,b.upper,b.lower,b.congruence⟩ : Yasuhara.Step4.Clause n) = c := by
        simpa [restoreClause,hg,hb,YasuharaUniformStep4.both] using h
      have hgs : gs.map YasuharaUniformLiterals.positiveCode = r.guards :=
        YasuharaUniformStep2.restoreList_sound _ _ (YasuharaUniformStep2.restorePositive_sound n) _ _ hg
      have hbody := restoreBody_sound n (Body.ofClause r) b hb
      rw [← he]
      change attach (gs.map YasuharaUniformLiterals.positiveCode) (bodyCode b) = r
      rw [hgs,hbody]
      rfl

def validateDNF (n : ℕ) := YasuharaUniformStep2.restoreList (validateClause n)
def restoreDNF (n : ℕ) := YasuharaUniformStep2.restoreList (restoreClause n)

theorem validateDNF_primrec : Primrec₂ validateDNF :=
  YasuharaUniformStep3.restoreList_primrec _ validateClause_primrec

theorem validateDNF_restore (n : ℕ) (d : YasuharaUniformStep4.DNF) :
    validateDNF n d = (restoreDNF n d).map YasuharaUniformStep4.outputCode := by
  unfold validateDNF
  rw [show validateClause n = (fun c => (restoreClause n c).map YasuharaUniformStep4.clauseCode)
    from funext (validateClause_restore n)]
  exact YasuharaUniformStep3.restoreList_map _ _ d

theorem restoreDNF_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    restoreDNF n (YasuharaUniformStep4.outputCode d) = some d :=
  YasuharaUniformStep2.restoreList_encode _ _ restoreClause_encode d

theorem restoreDNF_sound (n : ℕ) (r : YasuharaUniformStep4.DNF) (d : Yasuhara.Step4.DNF n)
    (h : restoreDNF n r = some d) : YasuharaUniformStep4.outputCode d = r :=
  YasuharaUniformStep2.restoreList_sound _ _ (restoreClause_sound n) r d h

def dnfRun (n : ℕ) (d : YasuharaUniformStep4.DNF) : Option Output := (validateDNF n d).map step5

theorem dnfRun_primrec : Primrec₂ dnfRun :=
  (Primrec.option_map₁ step5_primrec).comp validateDNF_primrec

theorem dnfRun_correct (n : ℕ) (d : YasuharaUniformStep4.DNF) :
    dnfRun n d = (restoreDNF n d).map (fun e => outputCode (Yasuhara.Step5.step5 e)) := by
  unfold dnfRun
  rw [validateDNF_restore]
  simp only [Option.map_map,Function.comp_def,step5_exact]

theorem dnfRun_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    dnfRun n (YasuharaUniformStep4.outputCode d) = some (outputCode (Yasuhara.Step5.step5 d)) := by
  rw [dnfRun_correct,restoreDNF_encode]; rfl
/-- Canonical raw fields use exactly the existing Step 4 DNF code. -/
def canonicalDNF (code : ℕ) : Option YasuharaUniformStep4.DNF :=
  (Encodable.decode code).bind (fun d => if Encodable.encode d = code then some d else none)

theorem canonicalDNF_primrec : Primrec canonicalDNF := by
  have hs : Primrec₂ (fun (code : ℕ) (d : YasuharaUniformStep4.DNF) =>
      if Encodable.encode d = code then some d else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonicalDNF_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    canonicalDNF (YasuharaStep4Computability.packDNF d) = some (YasuharaUniformStep4.outputCode d) := by
  rw [← YasuharaUniformStep4.outputCode_encode]
  simp [canonicalDNF,Encodable.encodek]

theorem canonicalDNF_sound (code : ℕ) (d : YasuharaUniformStep4.DNF)
    (h : canonicalDNF code = some d) : Encodable.encode d = code := by
  cases hd : Encodable.decode (α := YasuharaUniformStep4.DNF) code with
  | none => simp [canonicalDNF,hd] at h
  | some e =>
    by_cases he : Encodable.encode e = code
    · have hx : e = d := by simpa [canonicalDNF,hd,he] using h
      simpa only [hx] using he
    · simp [canonicalDNF,hd,he] at h

def step5Number (n code : ℕ) : Option ℕ :=
  (canonicalDNF code).bind (fun d => (dnfRun n d).map Encodable.encode)

theorem step5Number_primrec : Primrec₂ step5Number := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : YasuharaUniformStep4.DNF) =>
      (dnfRun p.1 d).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp
      (dnfRun_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind (canonicalDNF_primrec.comp Primrec.snd) hs

theorem step5Number_computable : Computable₂ step5Number := step5Number_primrec.to_comp

theorem step5Number_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    step5Number n (YasuharaStep4Computability.packDNF d) =
      some (YasuharaStep5Computability.packOutput (Yasuhara.Step5.step5 d)) := by
  simp [step5Number,canonicalDNF_encode,dnfRun_encode,outputCode_encode]

theorem step5Number_decode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    (step5Number n (YasuharaStep4Computability.packDNF d)).bind (YasuharaStep5Computability.unpackOutput n) =
      some (Yasuhara.Step5.step5 d) := by
  rw [step5Number_encode]
  exact YasuharaStep5Computability.unpack_packOutput _

theorem step5Number_legacy_on_encode {n : ℕ} (d : Yasuhara.Step4.DNF n) :
    step5Number n (YasuharaStep4Computability.packDNF d) =
      YasuharaStep5Computability.step5Number n (YasuharaStep4Computability.packDNF d) := by
  rw [step5Number_encode,YasuharaStep5Computability.step5Number_encode]

theorem step5Number_sound (n code out : ℕ) (h : step5Number n code = some out) :
    ∃ d : Yasuhara.Step4.DNF n, YasuharaStep4Computability.packDNF d = code ∧
      out = YasuharaStep5Computability.packOutput (Yasuhara.Step5.step5 d) := by
  cases hc : canonicalDNF code with
  | none => simp [step5Number,hc] at h
  | some raw =>
    have hr : (dnfRun n raw).map Encodable.encode = some out := by simpa [step5Number,hc] using h
    rw [dnfRun_correct] at hr
    cases hd : restoreDNF n raw with
    | none => simp [hd] at hr
    | some d =>
      have ho : Encodable.encode (outputCode (Yasuhara.Step5.step5 d)) = out := by simpa [hd] using hr
      refine ⟨d,?_,?_⟩
      · rw [← YasuharaUniformStep4.outputCode_encode,restoreDNF_sound n raw d hd]
        exact canonicalDNF_sound code raw hc
      · rw [outputCode_encode] at ho
        exact ho.symm

theorem step5Number_accepts_iff (n code : ℕ) :
    (∃ out, step5Number n code = some out) ↔ ∃ d : Yasuhara.Step4.DNF n, YasuharaStep4Computability.packDNF d = code := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,hd,_⟩ := step5Number_sound n code out h
    exact ⟨d,hd⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,step5Number_encode d⟩

theorem step5Number_reject (n code : ℕ) (h : YasuharaStep4Computability.unpackDNF n code = none) :
    step5Number n code = none := by
  cases hs : step5Number n code with
  | none => rfl
  | some out =>
    obtain ⟨d,hd,_⟩ := step5Number_sound n code out hs
    rw [← hd,YasuharaStep4Computability.unpack_packDNF] at h
    cases h

/-- Uniform pipeline composition, including all rejection paths. -/
def firstFiveNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformStep4.firstFourNumber n code).bind (step5Number n)

theorem firstFiveNumber_primrec : Primrec₂ firstFiveNumber := by
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) => step5Number p.1 d) :=
    step5Number_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind YasuharaUniformStep4.firstFourNumber_primrec hs

theorem firstFiveNumber_computable : Computable₂ firstFiveNumber := firstFiveNumber_primrec.to_comp

theorem firstFiveNumber_pipeline (n code : ℕ) :
    (YasuharaUniformStep4.firstFourNumber n code).bind (step5Number n) = firstFiveNumber n code := rfl

theorem firstFiveNumber_encode {n : ℕ} (q : QF (n+1)) :
    firstFiveNumber n (Encodable.encode q) =
      some (YasuharaStep5Computability.packOutput (Yasuhara.Step5.firstFive q)) := by
  unfold firstFiveNumber
  rw [YasuharaUniformStep4.firstFourNumber_encode]
  exact step5Number_encode (Yasuhara.Step4.firstFour q)

theorem firstFiveNumber_decode {n : ℕ} (q : QF (n+1)) :
    (firstFiveNumber n (Encodable.encode q)).bind (YasuharaStep5Computability.unpackOutput n) =
      some (Yasuhara.Step5.firstFive q) := by
  rw [firstFiveNumber_encode]
  exact YasuharaStep5Computability.unpack_packOutput _

theorem firstFiveNumber_legacy_on_encode {n : ℕ} (q : QF (n+1)) :
    firstFiveNumber n (Encodable.encode q) = YasuharaStep5Computability.firstFiveNumber n (Encodable.encode q) := by
  rw [firstFiveNumber_encode,YasuharaStep5Computability.firstFiveNumber_encode]

theorem firstFiveNumber_sound (n code out : ℕ) (h : firstFiveNumber n code = some out) :
    ∃ q : QF (n+1), Encodable.encode q = code ∧
      out = YasuharaStep5Computability.packOutput (Yasuhara.Step5.firstFive q) := by
  cases hs : YasuharaUniformStep4.firstFourNumber n code with
  | none => simp [firstFiveNumber,hs] at h
  | some d =>
    obtain ⟨q,hq,_⟩ := YasuharaUniformStep4.firstFourNumber_sound n code d hs
    refine ⟨q,hq,?_⟩
    rw [← hq,firstFiveNumber_encode] at h
    exact (Option.some.inj h).symm

theorem firstFiveNumber_reject (n code : ℕ) (h : Encodable.decode (α := QF (n+1)) code = none) :
    firstFiveNumber n code = none := by
  unfold firstFiveNumber
  rw [YasuharaUniformStep4.firstFourNumber_reject n code h]; rfl

theorem step5Number_semantics (n code out : ℕ) (h : step5Number n code = some out) (ρ : Env n) :
    ∃ d : Yasuhara.Step4.DNF n, ∃ o : Yasuhara.Step5.Output n,
      YasuharaStep4Computability.unpackDNF n code = some d ∧
      YasuharaStep5Computability.unpackOutput n out = some o ∧
      o.WellFormed ∧ (o.eval ρ ↔ ∃ x, Yasuhara.Step4.dnfEval d x ρ) := by
  obtain ⟨d,hd,ho⟩ := step5Number_sound n code out h
  refine ⟨d,Yasuhara.Step5.step5 d,?_,?_,Yasuhara.Step5.step5_wellFormed d,Yasuhara.Step5.step5_correct d ρ⟩
  · rw [← hd]; exact YasuharaStep4Computability.unpack_packDNF _
  · rw [ho]; exact YasuharaStep5Computability.unpack_packOutput _

theorem step5Number_partition (n code out : ℕ) (h : step5Number n code = some out) :
    ∃ d : Yasuhara.Step4.DNF n, ∃ o : Yasuhara.Step5.Output n,
      YasuharaStep4Computability.unpackDNF n code = some d ∧
      YasuharaStep5Computability.unpackOutput n out = some o ∧
      o.pending.length + o.independent.length = d.length := by
  obtain ⟨d,hd,ho⟩ := step5Number_sound n code out h
  refine ⟨d,Yasuhara.Step5.step5 d,?_,?_,Yasuhara.Step5.partition_length d⟩
  · rw [← hd]; exact YasuharaStep4Computability.unpack_packDNF _
  · rw [ho]; exact YasuharaStep5Computability.unpack_packOutput _

theorem firstFiveNumber_semantics (n code out : ℕ) (h : firstFiveNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step5.Output n,
      Encodable.decode code = some q ∧ YasuharaStep5Computability.unpackOutput n out = some o ∧
      o.WellFormed ∧ o.Bounded ∧ (o.eval ρ ↔ ∃ x, q.eval (push x ρ)) := by
  obtain ⟨q,hq,ho⟩ := firstFiveNumber_sound n code out h
  refine ⟨q,Yasuhara.Step5.firstFive q,?_,?_,Yasuhara.Step5.firstFive_wellFormed q,
    Yasuhara.Step5.firstFive_bounded q,Yasuhara.Step5.firstFive_correct q ρ⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep5Computability.unpack_packOutput _

theorem firstFiveNumber_render_semantics (n code out : ℕ) (h : firstFiveNumber n code = some out) (ρ : Env n) :
    ∃ q : QF (n+1), ∃ o : Yasuhara.Step5.Output n,
      Encodable.decode code = some q ∧ YasuharaStep5Computability.unpackOutput n out = some o ∧
      (o.render.eval ρ ↔ ∃ x, q.eval (push x ρ)) ∧ o.render.quantifierCount = o.pending.length := by
  obtain ⟨q,hq,ho⟩ := firstFiveNumber_sound n code out h
  refine ⟨q,Yasuhara.Step5.firstFive q,?_,?_,Yasuhara.Step5.firstFive_render_correct q ρ,
    Yasuhara.Step5.Output.render_quantifiers _⟩
  · rw [← hq]; exact Encodable.encodek q
  · rw [ho]; exact YasuharaStep5Computability.unpack_packOutput _

theorem empty_dnf_regression (n : ℕ) :
    (step5Number n (YasuharaStep4Computability.packDNF ([] : Yasuhara.Step4.DNF n))).bind
      (YasuharaStep5Computability.unpackOutput n) = some ⟨[],[]⟩ := by
  rw [step5Number_decode]; rfl

theorem guard_only_regression {n : ℕ} (gs : Yasuhara.Clause n) :
    (step5Number n (YasuharaStep4Computability.packDNF
      ([⟨gs,1,by decide,Term.zero,none,none,none⟩] : Yasuhara.Step4.DNF n))).bind
      (YasuharaStep5Computability.unpackOutput n) = some ⟨[],[gs]⟩ := by
  rw [step5Number_decode]; rfl

theorem duplicate_guards_regression (gs : List YasuharaUniformLiterals.PositiveCode) (t : TermTokens) :
    step5 [⟨gs,1,by decide,t,none,none,none⟩,⟨gs,1,by decide,t,none,none,none⟩] = ⟨[],[gs,gs]⟩ := rfl

theorem upper_only_regression (gs : List YasuharaUniformLiterals.PositiveCode) (t u : TermTokens) :
    step5 [⟨gs,1,by decide,t,some u,none,none⟩] =
      ⟨[⟨gs,⟨1,by decide,t,some u,none,none⟩⟩],[]⟩ := rfl

theorem lower_only_regression (gs : List YasuharaUniformLiterals.PositiveCode) (t l : TermTokens) :
    step5 [⟨gs,1,by decide,t,none,some l,none⟩] =
      ⟨[⟨gs,⟨1,by decide,t,none,some l,none⟩⟩],[]⟩ := rfl

theorem congruence_only_regression (gs : List YasuharaUniformLiterals.PositiveCode) (t : TermTokens)
    (c : Yasuhara.Step3.Constraint) :
    step5 [⟨gs,1,by decide,t,none,none,some c⟩] =
      ⟨[⟨gs,⟨1,by decide,t,none,none,some c⟩⟩],[]⟩ := rfl

theorem true_scope_zero_regression :
    (firstFiveNumber 0 (Encodable.encode (QF.top : QF 1))).bind (YasuharaStep5Computability.unpackOutput 0) =
      some ⟨[],[[]]⟩ := by
  rw [firstFiveNumber_decode]; rfl

theorem false_scope_zero_regression :
    (firstFiveNumber 0 (Encodable.encode (QF.bot : QF 1))).bind (YasuharaStep5Computability.unpackOutput 0) =
      some ⟨[],[]⟩ := by
  rw [firstFiveNumber_decode]; rfl

theorem absent_optional_term_regression (n : ℕ) : validateOptionalTerm n none = some none := rfl

theorem optional_scope_zero_rejected :
    validateOptionalTerm 0 (some [Encoding.Token.var,Encoding.Token.indexEnd]) = none := by
  rw [validateOptionalTerm_restore]; rfl

theorem optional_scope_one_accepted :
    validateOptionalTerm 1 (some [Encoding.Token.var,Encoding.Token.indexEnd]) =
      some (some [Encoding.Token.var,Encoding.Token.indexEnd]) := by
  rw [validateOptionalTerm_restore]; rfl

theorem malformed_residual_rejected (n : ℕ) (b : Body) (h : decodeTerm n b.residual = none) :
    validateBody n b = none := by
  rw [validateBody_restore]
  simp [restoreBody,h,YasuharaUniformStep4.both]

theorem malformed_guard_only_rejected (n : ℕ) (gs : List YasuharaUniformLiterals.PositiveCode)
    (t : TermTokens) (h : decodeTerm n t = none) :
    validateClause n ⟨gs,1,by decide,t,none,none,none⟩ = none := by
  unfold validateClause
  rw [malformed_residual_rejected n _ h]
  simp [YasuharaUniformStep4.both]

theorem canonicalDNF_reject (code : ℕ) (r : YasuharaUniformStep4.DNF)
    (hd : Encodable.decode code = some r) (he : Encodable.encode r ≠ code) : canonicalDNF code = none := by
  simp [canonicalDNF,hd,he]

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformStep5
