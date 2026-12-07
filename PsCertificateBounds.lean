module

public import PsProofSearch
public import PsCompleteness
public import YasuharaComplexity

/-!
Certificate budgets for the existing verifier. A b-bit budget permits the
natural numbers below 2^b. All target lengths use the original formula token
encoding. Proof tree nodes, prefix words and packed binary codes are distinct
measures. The budget is an effective worst-case bound by finite testing and
total minimization.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsCertificates.Bounds

abbrev Word := ComputabilityFoundation.TermTokens
abbrev Query := ℕ × ℕ

/-- The bounded scan checks precisely the half-open interval [0,fuel). -/
def hit (q : Query) (fuel : ℕ) : Bool :=
  Nat.rec false (fun k prev => if ProofSearch.accept q k = true then true else prev) fuel

theorem hit_primrec : Primrec₂ hit := by
  have h : Primrec₂ (fun (q : Query) (r : ℕ × Bool) =>
      if ProofSearch.accept q r.1 = true then true else r.2) :=
    Primrec.ite (Primrec.eq.comp
      (ProofSearch.accept_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const false) h

theorem hit_iff (q : Query) (fuel : ℕ) :
    hit q fuel = true ↔ ∃ k < fuel, ProofSearch.accept q k = true := by
  induction fuel with
  | zero => simp [hit]
  | succ m ih =>
    change (if ProofSearch.accept q m = true then true else hit q m) = true ↔ _
    by_cases hm : ProofSearch.accept q m = true
    · rw [ite_eq_left hm]
      exact ⟨fun _ => ⟨m, by omega, hm⟩, fun _ => rfl⟩
    · rw [ite_eq_right hm, ih]
      constructor
      · rintro ⟨k,hk,ha⟩
        exact ⟨k,by omega,ha⟩
      · rintro ⟨k,hk,ha⟩
        have hne : k ≠ m := by rintro rfl; exact hm ha
        exact ⟨k,by omega,ha⟩

def slots (b : ℕ) : ℕ := Nat.rec 1 (fun _ a => a+a) b

theorem slots_pow (b : ℕ) : slots b = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change slots b + slots b = _
    rw [ih,pow_succ,Nat.mul_two]

theorem slots_primrec : Primrec slots := by
  have h : Primrec₂ (fun (_ : ℕ) (a : ℕ) => a+a) := Primrec.nat_add.comp Primrec.snd Primrec.snd
  exact Primrec.nat_rec₁ 1 h

theorem slots_strict : StrictMono slots := by
  apply strictMono_nat_of_lt_succ
  intro b
  have hp : 0 < slots b := by rw [slots_pow]; positivity
  change slots b < slots b + slots b
  omega

def target (n : ℕ) (w : Word) : Query := (n,ComputabilityFoundation.pack w)

def required (q : Query) : Bool :=
  ComputabilityFoundation.YasuharaValidity.checkValidityNumber q.1 q.2

theorem required_primrec : Primrec required :=
  ComputabilityFoundation.YasuharaValidity.checkValidityNumber_primrec

theorem required_iff (q : Query) :
    required q = true ↔ ∃ A : Original.Syntax q.1, Numeric.formulaCode A = q.2 ∧
      PsCalculus.Provable PsCalculus.PsTheory A :=
  PsDerivations.Completeness.numeric_characteristic q.1 q.2

theorem required_witness (q : Query) (h : required q = true) :
    ∃ k, ProofSearch.accept q k = true := by
  rcases q with ⟨n,f⟩
  obtain ⟨A,hc,hp⟩ := (required_iff (n,f)).mp h
  change Numeric.formulaCode A = f at hc
  obtain ⟨k,hk⟩ := (Numeric.numeric_iff_provable A).mpr hp
  exact ⟨k,(congrArg (fun code => Numeric.verifyCode n code k) hc.symm).trans hk⟩

/-- At fixed scope and bit budget, test a finite list of input words. -/
def rows (p : ℕ × ℕ) (ws : List Word) : Bool :=
  ws.foldr (fun w tail => if required (target p.1 w) = true then
    hit (target p.1 w) (slots p.2) && tail else tail) true

theorem rows_primrec : Primrec₂ rows := by
  have hq : Primrec (fun z : ((ℕ × ℕ) × List Word) × (Word × Bool) =>
      target z.1.1.1 z.2.1) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (ComputabilityFoundation.pack_primrec.comp (Primrec.fst.comp Primrec.snd))
  have hb : Primrec (fun z : ((ℕ × ℕ) × List Word) × (Word × Bool) => slots z.1.1.2) :=
    slots_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have h : Primrec₂ (fun (a : (ℕ × ℕ) × List Word) (r : Word × Bool) =>
      if required (target a.1.1 r.1) = true then
        hit (target a.1.1 r.1) (slots a.1.2) && r.2 else r.2) :=
    Primrec.ite (Primrec.eq.comp (required_primrec.comp hq) (Primrec.const true))
      (ComputabilityFoundation.boolAnd_primrec.comp (hit_primrec.comp hq hb) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const true) h

theorem rows_iff (n b : ℕ) (ws : List Word) :
    rows (n,b) ws = true ↔ ∀ w ∈ ws, required (target n w) = true →
      ∃ k < slots b, ProofSearch.accept (target n w) k = true := by
  induction ws with
  | nil => simp [rows]
  | cons w ws ih =>
    change (if required (target n w) = true then hit (target n w) (slots b) && rows (n,b) ws
      else rows (n,b) ws) = true ↔ _
    cases hv : required (target n w) <;>
      simp [hv, ih, hit_iff]

def covered (p : ℕ × ℕ) (b : ℕ) : Bool :=
  rows (p.1,b) (Yasuhara.Complexity.words p.2)

theorem covered_primrec : Primrec₂ covered :=
  rows_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    (Yasuhara.Complexity.words_primrec.comp (Primrec.snd.comp Primrec.fst))

theorem member_length (L : ℕ) (w : Word) (hw : w ∈ Yasuhara.Complexity.words L) :
    w.length ≤ L := by
  induction L generalizing w with
  | zero =>
    change w ∈ [[]] at hw
    have he : w = [] := List.mem_singleton.mp hw
    simp [he]
  | succ L ih =>
    change w ∈ [] :: (Yasuhara.Complexity.words L).flatMap Yasuhara.Complexity.extensions at hw
    rcases List.mem_cons.mp hw with h | h
    · simp [h]
    · obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t,_,he⟩ := List.mem_map.mp hm
      subst w
      exact Nat.succ_le_succ (ih v hv)

def Fits (n L b : ℕ) : Prop :=
  ∀ A : Original.Syntax n, (Encoding.encodeFormula A).length ≤ L →
    PsCalculus.Provable PsCalculus.PsTheory A →
    ∃ k < slots b, Numeric.verifyCode n (Numeric.formulaCode A) k = true

theorem covered_iff (n L b : ℕ) : covered (n,L) b = true ↔ Fits n L b := by
  rw [show covered (n,L) b = rows (n,b) (Yasuhara.Complexity.words L) from rfl, rows_iff]
  constructor
  · intro h A hL hp
    have hr : required (target n (Encoding.encodeFormula A)) = true :=
      (required_iff _).mpr ⟨A,rfl,hp⟩
    exact h _ (Yasuhara.Complexity.words_cover _ _ hL) hr
  · intro h w hw hr
    obtain ⟨A,hc,hp⟩ := (required_iff (target n w)).mp hr
    have he : Encoding.encodeFormula A = w := ComputabilityFoundation.pack_injective hc
    have hL : (Encoding.encodeFormula A).length ≤ L :=
      (congrArg List.length he).le.trans (member_length L w hw)
    obtain ⟨k,hk,ha⟩ := h A hL hp
    exact ⟨k,hk,(congrArg (fun code => Numeric.verifyCode n code k) hc.symm).trans ha⟩

theorem finite_witness (n : ℕ) (ws : List Word) :
    ∃ K : ℕ, ∀ w ∈ ws, required (target n w) = true →
      ∃ k ≤ K, ProofSearch.accept (target n w) k = true := by
  induction ws with
  | nil => exact ⟨0,by simp⟩
  | cons w ws ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hv : required (target n w) = true
    · obtain ⟨c,hc⟩ := required_witness _ hv
      refine ⟨max c K, ?_⟩
      intro v hh hr
      rcases List.mem_cons.mp hh with rfl | ht
      · exact ⟨c,le_max_left _ _,hc⟩
      · obtain ⟨j,hj,ha⟩ := hK v ht hr
        exact ⟨j,hj.trans (le_max_right _ _),ha⟩
    · refine ⟨K, ?_⟩
      intro v hh hr
      rcases List.mem_cons.mp hh with rfl | ht
      · exact (hv hr).elim
      · exact hK v ht hr

theorem budget_exists (p : ℕ × ℕ) : ∃ b, covered p b = true := by
  obtain ⟨K,hK⟩ := finite_witness p.1 (Yasuhara.Complexity.words p.2)
  refine ⟨K+1,(rows_iff _ _ _).mpr ?_⟩
  intro w hw hr
  obtain ⟨k,hk,ha⟩ := hK w hw hr
  have ht := Yasuhara.Complexity.nat_le_two_pow (K+1)
  exact ⟨k, by rw [slots_pow]; omega, ha⟩

/-- Least binary capacity sufficient for every provable target in the size class. -/
def bits (p : ℕ × ℕ) : ℕ := Nat.find (budget_exists p)

theorem bits_spec (n L : ℕ) : Fits n L (bits (n,L)) :=
  (covered_iff _ _ _).mp (Nat.find_spec (budget_exists (n,L)))

theorem bits_min {n L b : ℕ} (h : Fits n L b) : bits (n,L) ≤ b :=
  Nat.find_min' (budget_exists (n,L)) ((covered_iff _ _ _).mpr h)

theorem bits_computable : Computable bits := by
  let test := fun (p : ℕ × ℕ) (b : ℕ) => Part.some (covered p b)
  have ht : Partrec₂ test := covered_primrec.to_comp.partrec₂
  have hs : Partrec (fun p => Nat.rfind (test p)) := Partrec.rfind ht
  have hm (p : ℕ × ℕ) : bits p ∈ Nat.rfind (test p) := by
    apply Nat.mem_rfind.mpr
    refine ⟨Part.mem_some_iff.mpr (Nat.find_spec (budget_exists p)).symm, ?_⟩
    intro j hj
    apply Part.mem_some_iff.mpr
    have hn : covered p j ≠ true := Nat.find_min (budget_exists p) hj
    cases h : covered p j with
    | false => rfl
    | true => exact (hn h).elim
  exact hs.of_eq_tot hm

theorem insufficient {n L b : ℕ} (hb : b < bits (n,L)) :
    ∃ A : Original.Syntax n, (Encoding.encodeFormula A).length ≤ L ∧
      PsCalculus.Provable PsCalculus.PsTheory A ∧
      ∀ k < slots b, Numeric.verifyCode n (Numeric.formulaCode A) k ≠ true := by
  classical
  by_contra hn
  have hf : Fits n L b := by
    intro A hL hp
    by_contra hnone
    apply hn
    exact ⟨A,hL,hp,fun k hk ha => hnone ⟨k,hk,ha⟩⟩
  exact (Nat.not_le_of_lt hb) (bits_min hf)

theorem bits_monotone (n : ℕ) {a b : ℕ} (h : a ≤ b) : bits (n,a) ≤ bits (n,b) :=
  bits_min (fun A hL hp => bits_spec n b A (hL.trans h) hp)

/-- A finite search with the uniform bound characterizes the original verifier. -/
theorem bounded_proof_iff {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) :
    hit (n,Numeric.formulaCode A) (slots (bits (n,L))) = true ↔
      ∀ ρ : Env n, Original.eval A ρ := by
  rw [hit_iff, ← PsDerivations.Completeness.provable_iff_valid A]
  constructor
  · rintro ⟨k,_,ha⟩
    exact (Numeric.numeric_iff_provable A).mp ⟨k,ha⟩
  · exact bits_spec n L A hL

/-- The previously verified least-code search returns a witness inside the
same binary budget on every valid target. -/
theorem least_search_fits {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) (hv : ∀ ρ, Original.eval A ρ) :
    ∃ k, k ∈ ProofSearch.formulaSearch A ∧ k < 2^(bits (n,L)) := by
  have hp := PsDerivations.Completeness.valid_complete A hv
  obtain ⟨k,hk⟩ := ProofSearch.formulaSearch_complete (A := A) hp
  obtain ⟨j,hj,ha⟩ := bits_spec n L A hL hp
  exact ⟨k,hk,by
    rw [← slots_pow]
    exact lt_of_le_of_lt (ProofSearch.formulaSearch_minimum hk ha) hj⟩

/-- Count MP nodes separately because each stores two formula fields. -/
def mpCount : {n : ℕ} → Certificate n → ℕ
  | _, .arithmetic _ => 0
  | _, .logical _ => 0
  | _, .ug c => mpCount c
  | _, .mp _ _ p q => mpCount p + mpCount q + 1

theorem prefix_length {n : ℕ} (c : Certificate n) :
    (Numeric.encodeList c).length = nodes c + 3*mpCount c + 1 := by
  induction c <;> simp_all [Numeric.encodeList, nodes, mpCount] <;> omega

/-- Maximum unpacked word length among all numbers below the capacity. -/
def wordLength (k : ℕ) : ℕ := ((Numeric.unpackFields k).getD []).length

def wordCap (cap : ℕ) : ℕ :=
  Nat.rec 0 (fun k prev => max (wordLength k) prev) cap

theorem wordLength_primrec : Primrec wordLength := by
  have hh : Primrec₂ (fun (_ : ℕ) (xs : List ℕ) => xs.length) := Primrec.list_length.comp Primrec.snd
  have h := Primrec.option_casesOn Numeric.unpackFields_primrec (Primrec.const 0) hh
  exact Primrec.of_eq h (fun k => by unfold wordLength; cases Numeric.unpackFields k <;> rfl)

theorem wordCap_primrec : Primrec wordCap := by
  have hs : Primrec₂ (fun (k prev : ℕ) => max (wordLength k) prev) :=
    Yasuhara.Complexity.maximum_primrec.comp (wordLength_primrec.comp Primrec.fst) Primrec.snd
  exact Primrec.nat_rec₁ 0 hs

theorem wordCap_covers (cap k : ℕ) (h : k < cap) : wordLength k ≤ wordCap cap := by
  induction cap with
  | zero => omega
  | succ cap ih =>
    change wordLength k ≤ max (wordLength cap) (wordCap cap)
    by_cases he : k = cap
    · subst k
      exact le_max_left _ _
    · exact (ih (by omega)).trans (le_max_right _ _)

def prefixBound (p : ℕ × ℕ) := wordCap (slots (bits p))

theorem prefixBound_computable : Computable prefixBound :=
  wordCap_primrec.to_comp.comp (slots_primrec.to_comp.comp bits_computable)

theorem typed_certificate_bound {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) (hv : ∀ ρ, Original.eval A ρ) :
    ∃ c : Certificate n, verify A c = true ∧ Numeric.encode c < 2^(bits (n,L)) ∧
      (Numeric.encodeList c).length ≤ prefixBound (n,L) ∧ nodes c ≤ prefixBound (n,L) := by
  obtain ⟨k,hk,ha⟩ := bits_spec n L A hL (PsDerivations.Completeness.valid_complete A hv)
  have hh := (Numeric.verifyCode_on_formula A k).mp ha
  cases hd : Numeric.decode n k with
  | none => simp [Numeric.checkCode,hd] at hh
  | some c =>
    have he := Numeric.decode_sound n k c hd
    have hc : verify A c = true := by
      rw [← Numeric.verifyCode_on_encodings, he]
      exact ha
    have hw := wordCap_covers _ k hk
    have hl : wordLength k = (Numeric.encodeList c).length := by
      rw [← he]
      unfold wordLength Numeric.encode
      rw [Numeric.unpackFields_pack]; rfl
    rw [hl] at hw
    refine ⟨c,hc,?_,hw,(Numeric.nodes_le_length c).trans hw⟩
    rw [he, ← slots_pow]
    exact hk

/-- Two fixed-length constructor patterns carry one bit per layer.
The index is used only in the range below slots k in the injection proof. -/
def indexedTerm (n : ℕ) : ℕ → ℕ → Term n
  | 0, _ => .zero
  | k+1, i => if i < slots k then .add .zero (.succ (indexedTerm n k i))
      else .add (.succ .zero) (indexedTerm n k (i-slots k))

theorem indexed_length (n k i : ℕ) :
    (Encoding.encodeTerm (indexedTerm n k i)).length = 3*k+1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases hi : i < slots k <;>
      simp [indexedTerm,hi,Encoding.encodeTerm,ih] <;> omega

theorem indexed_inj (n k i j : ℕ) (hi : i < slots k) (hj : j < slots k)
    (he : indexedTerm n k i = indexedTerm n k j) : i = j := by
  induction k generalizing i j with
  | zero =>
    change i < 1 at hi
    change j < 1 at hj
    omega
  | succ k ih =>
    change i < slots k + slots k at hi
    change j < slots k + slots k at hj
    by_cases h₁ : i < slots k <;> by_cases h₂ : j < slots k
    · simp [indexedTerm,h₁,h₂] at he
      exact ih i j h₁ h₂ he
    · simp [indexedTerm,h₁,h₂] at he
    · simp [indexedTerm,h₁,h₂] at he
    · simp [indexedTerm,h₁,h₂] at he
      have hsub := ih (i-slots k) (j-slots k) (by omega) (by omega) he
      omega

def reflexiveTarget (n k i : ℕ) : Original.Syntax n :=
  .eq (indexedTerm n k i) (indexedTerm n k i)

theorem reflexive_length (n k i : ℕ) :
    (Encoding.encodeFormula (reflexiveTarget n k i)).length = 6*k+3 := by
  simp only [reflexiveTarget, Encoding.encodeFormula, List.length_cons, List.length_append, indexed_length]
  omega

theorem reflexive_proof (n k i : ℕ) :
    PsCalculus.Provable PsCalculus.PsTheory (reflexiveTarget n k i) :=
  PsCalculus.term_reflexivity _ _

theorem conclusion_unique {n k i j c : ℕ} (hi : i < slots k) (hj : j < slots k)
    (ha : Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k i)) c = true)
    (hb : Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k j)) c = true) : i = j := by
  have h := Option.some.inj (((Numeric.verifyCode_on_formula _ _).mp ha).symm.trans
    ((Numeric.verifyCode_on_formula _ _).mp hb))
  change Original.Syntax.eq (indexedTerm n k i) (indexedTerm n k i) =
    Original.Syntax.eq (indexedTerm n k j) (indexedTerm n k j) at h
  exact indexed_inj n k i j hi hj (Original.Syntax.eq.inj h).1

/-- There must be at least as many available codes as distinct conclusions. -/
theorem family_capacity (n k b : ℕ) (witness : ∀ i : Fin (slots k), ∃ c < slots b,
    Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k i.val)) c = true) : k ≤ b := by
  classical
  let cert (i : Fin (slots k)) : Fin (slots b) :=
    ⟨Classical.choose (witness i), (Classical.choose_spec (witness i)).1⟩
  have ok (i : Fin (slots k)) :
      Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k i.val)) (cert i).val = true :=
    (Classical.choose_spec (witness i)).2
  have hinj : Function.Injective cert := by
    intro i j h
    apply Fin.ext
    apply conclusion_unique i.isLt j.isLt (ok i)
    rw [h]
    exact ok j
  have hc : slots k ≤ slots b := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective cert hinj
  by_contra hn
  have hb : b < k := by omega
  exact (Nat.not_lt_of_ge hc) (slots_strict hb)

theorem hard_reflexive_instance (n k b : ℕ) (hb : b < k) :
    ∃ i : Fin (slots k), ∀ c < slots b,
      Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k i.val)) c ≠ true := by
  classical
  by_contra hn
  have allFit (i : Fin (slots k)) : ∃ c < slots b,
      Numeric.verifyCode n (Numeric.formulaCode (reflexiveTarget n k i.val)) c = true := by
    by_contra hnone
    apply hn
    exact ⟨i, fun c hc ha => hnone ⟨c,hc,ha⟩⟩
  exact (Nat.not_le_of_lt hb) (family_capacity n k b allFit)

theorem linear_bit_lower_bound (n k : ℕ) : k ≤ bits (n,6*k+3) :=
  family_capacity n k _ (fun i =>
    bits_spec n (6*k+3) (reflexiveTarget n k i.val)
      (le_of_eq (reflexive_length n k i.val)) (reflexive_proof n k i.val))

theorem closed_bits_unbounded (b : ℕ) : ∃ L, b < bits (0,L) := by
  exact ⟨6*(b+1)+3, linear_bit_lower_bound 0 (b+1)⟩

end YuTong.Presburger.PsCertificates.Bounds
