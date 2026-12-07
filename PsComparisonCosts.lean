module

public import PsVerifierCosts

/-! Cost is the number of structural term/formula equality entries, with one
entry per compared constructor pair. Variable indices use one comparison.
The meter follows the original left-first Boolean conjunction. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

namespace YuTong.Presburger.PsCertificates.ComparisonCosts

abbrev Sample := Bool × ℕ

def unary (s : Sample) : Sample := (s.1,1+s.2)

def binary (s : Sample) (right : Unit → Sample) : Sample :=
  if s.1 then
    let t := right ()
    (t.1,1+s.2+t.2)
  else (false,1+s.2)

def Good (s : Sample) (answer : Bool) (budget : ℕ) : Prop :=
  s.1 = answer ∧ s.2 ≤ budget ∧ (answer = true → s.2 = budget)

theorem leaf_good (b : Bool) : Good (b,1) b 1 := ⟨rfl,le_rfl,fun _ => rfl⟩

theorem mismatch_good {m : ℕ} (hm : 1 ≤ m) : Good (false,1) false m := by
  exact ⟨rfl,hm,fun h => by cases h⟩

theorem unary_good {s : Sample} {a : Bool} {l : ℕ} (hs : Good s a l) :
    Good (unary s) a (1+l) := by
  obtain ⟨ha,hb,he⟩ := hs
  exact ⟨ha,Nat.add_le_add_left hb 1,fun h => congrArg (fun z : ℕ => 1+z) (he h)⟩

theorem binary_good {s : Sample} {right : Unit → Sample} {a b : Bool} {l r : ℕ}
    (hs : Good s a l) (ht : Good (right ()) b r) :
    Good (binary s right) (a && b) (1+l+r) := by
  obtain ⟨ha,hl,hae⟩ := hs
  obtain ⟨hb,hr,hbe⟩ := ht
  cases a with
  | false => simp [Good,binary,ha]; omega
  | true =>
    have hs' := hae rfl
    cases b with
    | false => simp [Good,binary,ha,hb,hs']; omega
    | true => simp [Good,binary,ha,hb,hs',hbe rfl]

def termTest {n : ℕ} : Term n → Term n → Sample
  | .zero,.zero => (true,1)
  | .var i,.var j => (decide (i=j),1)
  | .succ t,.succ u => unary (termTest t u)
  | .add s t,.add u v => binary (termTest s u) (fun _ => termTest t v)
  | _,_ => (false,1)

theorem term_good {n : ℕ} (y : Term n) :
    ∀ x, Good (termTest x y) (termEq x y) (Encoding.termSize y) := by
  induction y <;> intro x <;> cases x <;> simp only [termTest,termEq,Encoding.termSize] <;>
    first | exact leaf_good _ | apply mismatch_good; omega
          | apply unary_good; solve_by_elim
          | apply binary_good <;> solve_by_elim

def formulaTest : {n : ℕ} → Original.Syntax n → Original.Syntax n → Sample
  | _,.eq s t,.eq u v => binary (termTest s u) (fun _ => termTest t v)
  | _,.neg p,.neg q => unary (formulaTest p q)
  | _,.imp p q,.imp a b => binary (formulaTest p a) (fun _ => formulaTest q b)
  | _,.conj p q,.conj a b => binary (formulaTest p a) (fun _ => formulaTest q b)
  | _,.disj p q,.disj a b => binary (formulaTest p a) (fun _ => formulaTest q b)
  | _,.iff p q,.iff a b => binary (formulaTest p a) (fun _ => formulaTest q b)
  | _,.ex p,.ex q => unary (formulaTest p q)
  | _,.all p,.all q => unary (formulaTest p q)
  | _,_,_ => (false,1)

theorem formula_good {n : ℕ} (B : Original.Syntax n) :
    ∀ A, Good (formulaTest A B) (formulaEq A B) (Encoding.formulaSize B) := by
  induction B <;> intro A <;> cases A <;> simp only [formulaTest,formulaEq,Encoding.formulaSize] <;>
    first | apply mismatch_good; omega
          | apply unary_good; solve_by_elim
          | apply binary_good <;> solve_by_elim [term_good]

def matchTest {n : ℕ} (o : Option (Original.Syntax n)) (B : Original.Syntax n) : Sample :=
  match o with
  | none => (false,0)
  | some A => formulaTest A B

theorem match_good {n : ℕ} (o : Option (Original.Syntax n)) (B : Original.Syntax n) :
    Good (matchTest o B) (resultMatches o B) (Encoding.formulaSize B) := by
  cases o with
  | none => exact ⟨rfl,Nat.zero_le _,fun h => by cases h⟩
  | some A => exact formula_good B A

/-- On a fully successful proof every MP checks an implication and then
its antecedent. The annotations below are the actual tree fields. -/
def annotationBudget : {n : ℕ} → Certificate n → ℕ
  | _,.arithmetic _ => 0
  | _,.logical _ => 0
  | _,.ug p => annotationBudget p
  | _,.mp A B p q => annotationBudget p + Encoding.formulaSize (.imp A B) +
      annotationBudget q + Encoding.formulaSize A

/-- Typed checker result together with visits inside comparisons at MP nodes. -/
def walk : {n : ℕ} → Certificate n → Option (Original.Syntax n) × ℕ
  | _,.arithmetic w => (check (.arithmetic w),0)
  | _,.logical w => (some (logicalFormula w),0)
  | _,.ug p =>
    let sub := walk p
    (sub.1.map Original.Syntax.all,sub.2)
  | _,.mp A B p q =>
    let major := walk p
    let m := matchTest major.1 (.imp A B)
    if m.1 then
      let minor := walk q
      let t := matchTest minor.1 A
      (if t.1 then some B else none,major.2+m.2+minor.2+t.2)
    else (none,major.2+m.2)

theorem walk_answer {n : ℕ} (c : Certificate n) : (walk c).1 = check c := by
  induction c with
  | arithmetic => rfl
  | logical => rfl
  | ug p ih => simp only [walk,check,ih]
  | mp A B p q ihp ihq =>
    have h₁ := (match_good (check p) (.imp A B)).1
    have h₂ := (match_good (check q) A).1
    cases h : resultMatches (check p) (.imp A B) <;> simp [walk,check,ihp,ihq,h₁,h₂,h]

theorem walk_limit {n : ℕ} (c : Certificate n) : (walk c).2 ≤ annotationBudget c := by
  induction c with
  | arithmetic => rfl
  | logical => rfl
  | ug p ih => exact ih
  | mp A B p q ihp ihq =>
    have hm := (match_good (walk p).1 (.imp A B)).2.1
    have ht := (match_good (walk q).1 A).2.1
    cases h : (matchTest (walk p).1 (.imp A B)).1 <;>
      simp only [walk,annotationBudget,h,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem walk_full {n : ℕ} (c : Certificate n) :
    ∀ {F}, check c = some F → (walk c).2 = annotationBudget c := by
  induction c with
  | arithmetic => intros; rfl
  | logical => intros; rfl
  | ug p ih =>
    intro F h
    cases hp : check p with
    | none => simp [check,hp] at h
    | some G => exact ih hp
  | mp A B p q ihp ihq =>
    intro F h
    have both : resultMatches (check p) (.imp A B) = true ∧ resultMatches (check q) A = true := by
      cases hm : resultMatches (check p) (.imp A B) <;> cases ht : resultMatches (check q) A <;>
        simp_all [check]
    have hp := (resultMatches_correct _ _).mp both.1
    have hq := (resultMatches_correct _ _).mp both.2
    have maj := match_good (check p) (.imp A B)
    have minr := match_good (check q) A
    simp only [walk,walk_answer,maj.1,both.1,ite_true,annotationBudget,
      ihp hp,ihq hq,maj.2.2 both.1,minr.2.2 both.2]

def finalTest {n : ℕ} (A : Original.Syntax n) (c : Certificate n) : Sample :=
  let w := walk c
  let t := matchTest w.1 (PsCalculus.expand A)
  (t.1,w.2+t.2)

theorem final_good {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    Good (finalTest A c) (verify A c) (annotationBudget c + Encoding.formulaSize (PsCalculus.expand A)) := by
  let F := PsCalculus.expand A
  have hm := match_good (check c) F
  have hs := walk_limit c
  change Good ((matchTest (walk c).1 F).1,(walk c).2+(matchTest (walk c).1 F).2)
    (resultMatches (check c) F) _
  rw [walk_answer]
  refine ⟨hm.1,Nat.add_le_add hs hm.2.1,?_⟩
  intro ok
  rw [walk_full c ((resultMatches_correct _ _).mp ok),hm.2.2 ok]

def publicTest (n f k : ℕ) : Sample :=
  match Numeric.formulaDecode n f with
  | none => (false,0)
  | some A =>
    match Numeric.decode n k with
    | none => (false,0)
    | some c => finalTest A c

theorem public_answer (n f k : ℕ) : (publicTest n f k).1 = ProofSearch.accept (n,f) k := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [publicTest,ProofSearch.accept,Numeric.verifyCode,hf]
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [publicTest,ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,hf,hd,resultMatches]
    | some c => simpa [publicTest,ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,hf,hd,verify] using
        (final_good A c).1

theorem encoded_good {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    Good (publicTest n (Numeric.formulaCode A) (Numeric.encode c)) (verify A c)
      (annotationBudget c + Encoding.formulaSize (PsCalculus.expand A)) := by
  simpa only [publicTest,Numeric.formulaDecode_code,Numeric.decode_encode] using final_good A c

/-- Every field is allowed an additive allowance; actual MP annotations occupy
individual numeric formula fields. Extra fields can only increase the bound. -/
def tokenCount (f : ℕ) : ℕ := ((ComputabilityFoundation.unpack f).getD []).length

theorem tokenCount_code {n : ℕ} (A : Original.Syntax n) :
    tokenCount (Numeric.formulaCode A) = (Encoding.encodeFormula A).length := by
  simp [tokenCount,Numeric.formulaCode,ComputabilityFoundation.unpack_pack]

def fieldSum (xs : List ℕ) : ℕ := xs.foldr (fun f acc => 1+2*tokenCount f+acc) 0

theorem fieldSum_append (xs ys : List ℕ) : fieldSum (xs++ys) = fieldSum xs + fieldSum ys := by
  induction xs with
  | nil => simp [fieldSum]
  | cons a xs ih =>
    change 1+2*tokenCount a+fieldSum (xs++ys) = (1+2*tokenCount a+fieldSum xs)+fieldSum ys
    rw [ih]; omega

theorem annotation_fields {n : ℕ} (c : Certificate n) :
    annotationBudget c ≤ fieldSum (Numeric.encodeList c) := by
  induction c with
  | arithmetic => exact Nat.zero_le _
  | logical => exact Nat.zero_le _
  | ug p ih =>
    change annotationBudget p ≤ 1+2*tokenCount 3+fieldSum (Numeric.encodeList p)
    omega
  | mp A B p q ihp ihq =>
    have ha := Encoding.formulaSize_le_length A
    have hb := Encoding.formulaSize_le_length B
    change annotationBudget p + (1+Encoding.formulaSize A+Encoding.formulaSize B) +
      annotationBudget q + Encoding.formulaSize A ≤
      1+2*tokenCount 2+(1+2*tokenCount (Numeric.formulaCode A)+
      (1+2*tokenCount (Numeric.formulaCode B)+fieldSum (Numeric.encodeList p++Numeric.encodeList q)))
    rw [tokenCount_code,tokenCount_code,fieldSum_append]
    omega

def allowance (k : ℕ) : ℕ := fieldSum ((Numeric.unpackFields k).getD [])

theorem decoded_allowance {n k : ℕ} {c : Certificate n} (hd : Numeric.decode n k = some c) :
    annotationBudget c ≤ allowance k := by
  rw [← Numeric.decode_sound n k c hd]
  simpa [allowance,Numeric.encode,Numeric.unpackFields_pack] using annotation_fields c

theorem tokenCount_primrec : Primrec tokenCount := by
  have hl : Primrec₂ (fun (_ : ℕ) (xs : List Encoding.Token) => xs.length) :=
    Primrec.list_length.comp Primrec.snd
  have h := Primrec.option_casesOn ComputabilityFoundation.unpack_primrec (Primrec.const 0) hl
  exact Primrec.of_eq h (fun k => by unfold tokenCount; cases ComputabilityFoundation.unpack k <;> rfl)

theorem fieldSum_primrec : Primrec fieldSum := by
  have step : Primrec₂ (fun (_ : List ℕ) (r : ℕ × ℕ) => 1+2*tokenCount r.1+r.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (tokenCount_primrec.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) step

theorem allowance_primrec : Primrec allowance := by
  have hs : Primrec₂ (fun (_ : ℕ) (xs : List ℕ) => fieldSum xs) := fieldSum_primrec.comp Primrec.snd
  have h := Primrec.option_casesOn Numeric.unpackFields_primrec (Primrec.const 0) hs
  exact Primrec.of_eq h (fun k => by unfold allowance; cases Numeric.unpackFields k <;> rfl)

def fieldPrefix (cap : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc+allowance k) cap

theorem fieldPrefix_primrec : Primrec fieldPrefix := by
  have step : Primrec₂ (fun k acc : ℕ => acc + allowance k) :=
    Primrec.nat_add.comp Primrec.snd (allowance_primrec.comp Primrec.fst)
  exact Primrec.nat_rec₁ 0 step

theorem fieldPrefix_mono : Monotone fieldPrefix := by
  apply monotone_nat_of_le_succ
  intro k
  change fieldPrefix k ≤ fieldPrefix k+allowance k
  omega

/-- A deliberately coarse size bound for actual abbreviation expansion. -/
def growth (l : ℕ) : ℕ := 16^l

theorem growth_mono : Monotone growth := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [growth,pow_succ]
  omega

theorem growth_dom (k : ℕ) : k ≤ growth k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hp : 0 < 16^k := by positivity
    simp only [growth,pow_succ] at ih ⊢
    omega

theorem unary_growth (m : ℕ) : 3+growth m ≤ growth (1+m) := by
  have hp : 0 < 16^m := by positivity
  rw [Nat.add_comm 1 m]
  simp only [growth,pow_succ]; omega

theorem binary_growth (m n : ℕ) : 5+2*growth m+2*growth n ≤ growth (1+m+n) := by
  have hm : 1 ≤ 16^m := Nat.succ_le_of_lt (by positivity)
  have hn : 1 ≤ 16^n := Nat.succ_le_of_lt (by positivity)
  have ha : 16^m ≤ 16^m*16^n := by simpa using Nat.mul_le_mul_left (16^m) hn
  have hb : 16^n ≤ 16^m*16^n := by simpa using Nat.mul_le_mul_right (16^n) hm
  rw [show 1+m+n = (m+n)+1 by omega]
  simp only [growth,pow_succ,pow_add]
  omega

theorem expanded_bound {n : ℕ} (A : Original.Syntax n) :
    Encoding.formulaSize (PsCalculus.expand A) ≤ growth (Encoding.formulaSize A) := by
  induction A with
  | eq s t => exact growth_dom _
  | neg A ih | all A ih | ex A ih =>
    have hu := unary_growth (Encoding.formulaSize A)
    simp only [PsCalculus.expand,Encoding.formulaSize]; omega
  | conj A B ia ib | disj A B ia ib | imp A B ia ib | iff A B ia ib =>
    have hb := binary_growth (Encoding.formulaSize A) (Encoding.formulaSize B)
    simp only [PsCalculus.expand,Encoding.formulaSize]; omega

theorem public_limit (n f k : ℕ) :
    (publicTest n f k).2 ≤ allowance k + growth (tokenCount f) := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [publicTest,hf]
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [publicTest,hf,hd]
    | some c =>
      have hl : (Encoding.encodeFormula A).length = tokenCount f := by
        cases hx : ComputabilityFoundation.unpack f with
        | none => simp [Numeric.formulaDecode,hx] at hf
        | some xs =>
          have he : Encoding.decode n xs = some A := by simpa [Numeric.formulaDecode,hx] using hf
          simp [tokenCount,hx,Encoding.decode_sound n xs A he]
      have hb := (expanded_bound A).trans (growth_mono ((Encoding.formulaSize_le_length A).trans hl.le))
      simpa only [publicTest,hf,hd] using
        (final_good A c).2.1.trans (Nat.add_le_add (decoded_allowance hd) hb)

def sumComparisons (q : Bounds.Query) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumComparisons q k + (publicTest q.1 q.2 k).2

theorem sum_limit (q : Bounds.Query) (c : ℕ) :
    sumComparisons q c ≤ fieldPrefix c + c*growth (tokenCount q.2) := by
  induction c with
  | zero => simp [sumComparisons,fieldPrefix]
  | succ c ih =>
    have h := public_limit q.1 q.2 c
    change sumComparisons q c + _ ≤ (fieldPrefix c+allowance c) + (c+1)*_
    rw [Nat.add_mul,one_mul]
    omega

def combinedBound (b l : ℕ) : ℕ :=
  Bounds.slots b * (2*Bounds.wordCap (Bounds.slots b)+1) +
  (fieldPrefix (Bounds.slots b) + Bounds.slots b * growth l)

theorem combined_search (q : Bounds.Query) {b c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept q) (SearchCosts.start b) out c v p) :
    (VerifierCosts.totals q c).parser + (VerifierCosts.totals q c).checker +
      sumComparisons q c ≤ combinedBound b (tokenCount q.2) := by
  have hc : c ≤ Bounds.slots b := by simpa only [Bounds.slots_pow] using (SearchCosts.start_cost tr).1
  have ht := (VerifierCosts.search_bound q tr).1
  rw [← Bounds.slots_pow b] at ht
  exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_right _ hc))
    ((sum_limit q c).trans (Nat.add_le_add (fieldPrefix_mono hc) (Nat.mul_le_mul_right _ hc)))

theorem growth_primrec : Primrec growth := by
  have step : Primrec₂ (fun (_ r : ℕ) => r*16) := Primrec.nat_mul.comp Primrec.snd (Primrec.const 16)
  have h := Primrec.nat_rec₁ 1 step
  apply Primrec.of_eq h
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simpa only [growth,pow_succ] using congrArg (fun r : ℕ => r*16) ih

theorem combinedBound_primrec : Primrec₂ combinedBound := by
  have cap : Primrec (fun p : ℕ × ℕ => Bounds.slots p.1) := Bounds.slots_primrec.comp Primrec.fst
  have width := Bounds.wordCap_primrec.comp cap
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp cap (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) width) (Primrec.const 1)))
    (Primrec.nat_add.comp (fieldPrefix_primrec.comp cap)
      (Primrec.nat_mul.comp cap (growth_primrec.comp Primrec.snd)))

def classBound (p : ℕ × ℕ) : ℕ := combinedBound (Bounds.bits p) p.2

theorem classBound_computable : Computable classBound := by
  have h : Computable₂ combinedBound := combinedBound_primrec.to_comp
  exact h.comp Bounds.bits_computable Computable.snd

theorem class_search {n : ℕ} (A : Original.Syntax n) (L : ℕ)
    (hL : (Encoding.encodeFormula A).length ≤ L) {c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept (n,Numeric.formulaCode A))
      (SearchCosts.start (Bounds.bits (n,L))) out c v p) :
    (VerifierCosts.totals (n,Numeric.formulaCode A) c).parser +
    (VerifierCosts.totals (n,Numeric.formulaCode A) c).checker +
    sumComparisons (n,Numeric.formulaCode A) c ≤ classBound (n,L) := by
  have h := combined_search _ tr
  have hl : tokenCount (Numeric.formulaCode A) ≤ L := (tokenCount_code A).le.trans hL
  apply h.trans
  unfold classBound combinedBound
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (growth_mono hl)) _) _

/-- A one-node K certificate isolates final target comparison. -/
def base (n : ℕ) : Original.Syntax n := .eq .zero .zero

def nested (n : ℕ) : ℕ → Original.Syntax n
  | 0 => base n
  | k+1 => .iff (nested n k) (base n)

def target (n k : ℕ) : Original.Syntax n := .imp (base n) (.imp (nested n k) (base n))

def witness (n k : ℕ) : Certificate n := .logical (.k (base n) (nested n k))

theorem nested_length (n k : ℕ) : (Encoding.encodeFormula (nested n k)).length = 4*k+3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Encoding.Token.iff :: (Encoding.encodeFormula (nested n k) ++ Encoding.encodeFormula (base n))).length = _
    simp only [List.length_cons,List.length_append,ih]
    change 4*k+3+3+1 = _
    omega

theorem target_length (n k : ℕ) : (Encoding.encodeFormula (target n k)).length = 4*k+11 := by
  simp only [target,Encoding.encodeFormula,List.length_cons,List.length_append,nested_length]
  change 3 + (4*k+3+3+1) + 1 = _
  omega

theorem nested_expanded (n k : ℕ) :
    Encoding.formulaSize (PsCalculus.expand (nested n k)) + 11 = 14 * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nested,PsCalculus.expand,Encoding.formulaSize,pow_succ]
    change 1+(1+(1+Encoding.formulaSize (PsCalculus.expand (nested n k))+3)+
      (1+(1+3+Encoding.formulaSize (PsCalculus.expand (nested n k)))))+11 = 14*(2^k*2)
    omega

theorem target_expanded (n k : ℕ) :
    Encoding.formulaSize (PsCalculus.expand (target n k))+3 = 14*2^k := by
  have h := nested_expanded n k
  change (1+3+(1+Encoding.formulaSize (PsCalculus.expand (nested n k))+3))+3 = _
  omega

theorem witness_accepts (n k : ℕ) : verify (target n k) (witness n k) = true := by
  apply (verify_correct _ _).mpr
  rfl

theorem one_node_family (n k : ℕ) :
    (Encoding.encodeFormula (target n k)).length = 4*k+11 ∧ nodes (witness n k) = 1 ∧
    (publicTest n (Numeric.formulaCode (target n k)) (Numeric.encode (witness n k))).1 = true ∧
    (publicTest n (Numeric.formulaCode (target n k)) (Numeric.encode (witness n k))).2 + 3 = 14*2^k := by
  have h := encoded_good (target n k) (witness n k)
  have ha := witness_accepts n k
  refine ⟨target_length n k,rfl,h.1.trans ha,?_⟩
  rw [h.2.2 ha]
  change (0+Encoding.formulaSize (PsCalculus.expand (target n k)))+3 = _
  simpa only [Nat.zero_add] using target_expanded n k

theorem every_accepted_code (n k j : ℕ)
    (h : ProofSearch.accept (n,Numeric.formulaCode (target n k)) j = true) :
    14*2^k ≤ (publicTest n (Numeric.formulaCode (target n k)) j).2 + 3 := by
  cases hd : Numeric.decode n j with
  | none => simp [ProofSearch.accept,Numeric.verifyCode,Numeric.formulaDecode_code,Numeric.checkCode,hd,resultMatches] at h
  | some c =>
    have ha : verify (target n k) c = true := by
      simpa [ProofSearch.accept,Numeric.verifyCode,Numeric.formulaDecode_code,Numeric.checkCode,hd,verify] using h
    have he := (final_good (target n k) c).2.2 ha
    have hs := target_expanded n k
    simp only [publicTest,Numeric.formulaDecode_code,hd]
    omega

theorem reject_different_roots (n : ℕ) (A B : Original.Syntax n) :
    formulaTest (.neg A) (.all (PsLogic.liftFormula B)) = (false,1) := rfl

end YuTong.Presburger.PsCertificates.ComparisonCosts
