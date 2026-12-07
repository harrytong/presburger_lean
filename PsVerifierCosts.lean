module

public import PsCertificateSearchCosts

/-! Structural cost semantics for the original numeric verifier. A unit is an
entry to Numeric.parse or to the typed proof checker. Guards and field
operations keep their original semantics. Reading a large Nat, expanding a
formula, comparing annotations and canonical re-encoding have separate costs.
Counters describe the specified evaluation order, not compiled allocation. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.PsCertificates.VerifierCosts

/-- Count entries to the existing prefix parser, including a failing entry.
The first child supplies the exact suffix at which the second child starts. -/
def parseVisits : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | f+1, n, 2 :: a :: b :: xs =>
    match Numeric.formulaDecode n a with
    | none => 1
    | some _ =>
      match Numeric.formulaDecode n b with
      | none => 1
      | some _ =>
        let left := parseVisits f n xs
        match Numeric.parse f n xs with
        | none => 1 + left
        | some (_,tail) => 1 + left + parseVisits f n tail
  | f+1, n, 3 :: xs => 1 + parseVisits f (n+1) xs
  | _+1, _, _ => 1

/-- Single traversal returning the parsed certificate/suffix and the count
together. Children are evaluated only when all preceding operations succeed. -/
def measuredParse : ℕ → (n : ℕ) → List ℕ → Option (Certificate n × List ℕ) × ℕ
  | 0, _, _ => (none,1)
  | _+1, _, 0 :: w :: xs =>
    ((Numeric.arithmeticDecode w).map (fun a => (Certificate.arithmetic a,xs)),1)
  | _+1, n, 1 :: w :: xs =>
    ((Numeric.logicalDecode n w).map (fun a => (Certificate.logical a,xs)),1)
  | f+1, n, 2 :: a :: b :: xs =>
    match Numeric.formulaDecode n a with
    | none => (none,1)
    | some A =>
      match Numeric.formulaDecode n b with
      | none => (none,1)
      | some B =>
        let major := measuredParse f n xs
        match major.1 with
        | none => (none,1+major.2)
        | some (p,tail) =>
          let minor := measuredParse f n tail
          (minor.1.map (fun z => (Certificate.mp A B p z.1,z.2)),1+major.2+minor.2)
  | f+1, n, 3 :: xs =>
    let body := measuredParse f (n+1) xs
    (body.1.map (fun z => (Certificate.ug z.1,z.2)),1+body.2)
  | _+1, _, _ => (none,1)

theorem measuredParse_spec (fuel n : ℕ) (xs : List ℕ) :
    measuredParse fuel n xs = (Numeric.parse fuel n xs,parseVisits fuel n xs) := by
  induction fuel generalizing n xs with
  | zero => rfl
  | succ f ih =>
    rcases xs with _ | ⟨tag,xs⟩
    · rfl
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · rcases xs with _ | ⟨w,rest⟩
      · rfl
      cases h : Numeric.arithmeticDecode w <;> simp [measuredParse,Numeric.parse,parseVisits,h]
    · rcases xs with _ | ⟨w,rest⟩
      · rfl
      cases h : Numeric.logicalDecode n w <;> simp [measuredParse,Numeric.parse,parseVisits,h]
    · rcases xs with _ | ⟨a,xs⟩
      · rfl
      rcases xs with _ | ⟨b,rest⟩
      · rfl
      cases ha : Numeric.formulaDecode n a with
      | none => simp [measuredParse,Numeric.parse,parseVisits,ha]
      | some A =>
        cases hb : Numeric.formulaDecode n b with
        | none => simp [measuredParse,Numeric.parse,parseVisits,ha,hb]
        | some B =>
          cases hp : Numeric.parse f n rest with
          | none => simp [measuredParse,Numeric.parse,parseVisits,ha,hb,ih,hp]
          | some z =>
            rcases z with ⟨p,tail⟩
            cases hq : Numeric.parse f n tail with
            | none => simp [measuredParse,Numeric.parse,parseVisits,ha,hb,ih,hp,hq]
            | some z =>
              rcases z with ⟨q,rest'⟩
              simp [measuredParse,Numeric.parse,parseVisits,ha,hb,ih,hp,hq]
    · cases hp : Numeric.parse f (n+1) xs with
      | none => simp [measuredParse,Numeric.parse,parseVisits,ih,hp]
      | some z =>
        rcases z with ⟨body,rest⟩
        simp [measuredParse,Numeric.parse,parseVisits,ih,hp]
    · rfl

/-- A successful call must pay for every visited node out of the consumed
prefix. Failure permits one final entry at an empty suffix. -/
def ParseBound {n : ℕ} (len work : ℕ) : Option (Certificate n × List ℕ) → Prop
  | none => work ≤ len + 1
  | some (_,tail) => work + tail.length ≤ len

theorem parse_bound (fuel n : ℕ) (xs : List ℕ) :
    ParseBound xs.length (parseVisits fuel n xs) (Numeric.parse fuel n xs) := by
  induction fuel generalizing n xs with
  | zero => simp [Numeric.parse,parseVisits,ParseBound]
  | succ f ih =>
    rcases xs with _ | ⟨tag,xs⟩
    · simp [Numeric.parse,parseVisits,ParseBound]
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · rcases xs with _ | ⟨w,rest⟩
      · simp [Numeric.parse,parseVisits,ParseBound]
      cases h : Numeric.arithmeticDecode w <;> simp [Numeric.parse,parseVisits,ParseBound,h]; omega
    · rcases xs with _ | ⟨w,rest⟩
      · simp [Numeric.parse,parseVisits,ParseBound]
      cases h : Numeric.logicalDecode n w <;> simp [Numeric.parse,parseVisits,ParseBound,h]; omega
    · rcases xs with _ | ⟨a,xs⟩
      · simp [Numeric.parse,parseVisits,ParseBound]
      rcases xs with _ | ⟨b,rest⟩
      · simp [Numeric.parse,parseVisits,ParseBound]
      cases ha : Numeric.formulaDecode n a with
      | none => simp [Numeric.parse,parseVisits,ParseBound,ha]
      | some A =>
        cases hb : Numeric.formulaDecode n b with
        | none => simp [Numeric.parse,parseVisits,ParseBound,ha,hb]
        | some B =>
          have hl := ih n rest
          cases hp : Numeric.parse f n rest with
          | none =>
            simp only [hp,ParseBound] at hl
            simp [Numeric.parse,parseVisits,ParseBound,ha,hb,hp]; omega
          | some p =>
            rcases p with ⟨major,tail⟩
            simp only [hp,ParseBound] at hl
            have hr := ih n tail
            cases hq : Numeric.parse f n tail with
            | none =>
              simp only [hq,ParseBound] at hr
              simp [Numeric.parse,parseVisits,ParseBound,ha,hb,hp,hq]; omega
            | some q =>
              rcases q with ⟨minor,rest'⟩
              simp only [hq,ParseBound] at hr
              simp [Numeric.parse,parseVisits,ParseBound,ha,hb,hp,hq]; omega
    · have hh := ih (n+1) xs
      cases hp : Numeric.parse f (n+1) xs with
      | none =>
        simp only [hp,ParseBound] at hh
        simp [Numeric.parse,parseVisits,ParseBound,hp]; omega
      | some p =>
        rcases p with ⟨d,rest⟩
        simp only [hp,ParseBound] at hh
        simp [Numeric.parse,parseVisits,ParseBound,hp]; omega
    · simp [Numeric.parse,parseVisits,ParseBound]

theorem parse_limit (fuel n : ℕ) (xs : List ℕ) :
    parseVisits fuel n xs ≤ xs.length + 1 := by
  have hb := parse_bound fuel n xs
  cases hd : Numeric.parse fuel n xs with
  | none => simpa only [hd,ParseBound] using hb
  | some p =>
    rcases p with ⟨d,tail⟩
    simp only [hd,ParseBound] at hb
    omega

theorem parse_encoded {n : ℕ} (c : Certificate n) (fuel : ℕ) (rest : List ℕ)
    (hf : nodes c ≤ fuel) :
    parseVisits fuel n (Numeric.encodeList c ++ rest) = nodes c := by
  induction c generalizing fuel rest with
  | arithmetic w =>
    cases fuel with
    | zero => simp [nodes] at hf
    | succ f => rfl
  | logical w =>
    cases fuel with
    | zero => simp [nodes] at hf
    | succ f => rfl
  | ug p ih =>
    cases fuel with
    | zero => simp [nodes] at hf
    | succ f =>
      have hp : nodes p ≤ f := by simp only [nodes] at hf; omega
      simp [Numeric.encodeList,parseVisits,nodes,ih f rest hp]
  | mp A B p q ihp ihq =>
    cases fuel with
    | zero => simp [nodes] at hf
    | succ f =>
      have hp : nodes p ≤ f := by simp only [nodes] at hf; omega
      have hq : nodes q ≤ f := by simp only [nodes] at hf; omega
      simp [Numeric.encodeList,parseVisits,nodes,List.append_assoc,Numeric.formulaDecode_code,
        Numeric.parse_encode p f (Numeric.encodeList q ++ rest) hp,
        ihp f (Numeric.encodeList q ++ rest) hp, ihq f rest hq]

/-- Short-circuit checking visits the minor premise only after the major
premise has returned the required implication. -/
def treeVisits : {n : ℕ} → Certificate n → ℕ
  | _, .arithmetic _ => 1
  | _, .logical _ => 1
  | _, .ug p => 1 + treeVisits p
  | _, .mp A B p q =>
    if resultMatches (check p) (.imp A B) then 1 + treeVisits p + treeVisits q
    else 1 + treeVisits p

def treeDepth : {n : ℕ} → Certificate n → ℕ
  | _, .arithmetic _ => 1
  | _, .logical _ => 1
  | _, .ug p => 1 + treeDepth p
  | _, .mp A B p q =>
    if resultMatches (check p) (.imp A B) then 1 + max (treeDepth p) (treeDepth q)
    else 1 + treeDepth p

/-- Single-pass typed checker instrumented with entry and active-frame counts. -/
def measuredCheck : {n : ℕ} → Certificate n → Option (Original.Syntax n) × ℕ × ℕ
  | _, .arithmetic w => (check (.arithmetic w),1,1)
  | _, .logical w => (some (logicalFormula w),1,1)
  | _, .ug p =>
    let child := measuredCheck p
    (child.1.map Original.Syntax.all,1+child.2.1,1+child.2.2)
  | _, .mp A B p q =>
    let major := measuredCheck p
    if resultMatches major.1 (.imp A B) then
      let minor := measuredCheck q
      (if resultMatches minor.1 A then some B else none,
        1+major.2.1+minor.2.1,1+max major.2.2 minor.2.2)
    else (none,1+major.2.1,1+major.2.2)

theorem measuredCheck_spec {n : ℕ} (c : Certificate n) :
    measuredCheck c = (check c,treeVisits c,treeDepth c) := by
  induction c with
  | arithmetic => rfl
  | logical => rfl
  | ug p ih => simp only [measuredCheck,check,treeVisits,treeDepth,ih]
  | mp A B p q ihp ihq =>
    cases h : resultMatches (check p) (.imp A B) <;>
      simp [measuredCheck,check,treeVisits,treeDepth,ihp,ihq,h]

theorem tree_limit {n : ℕ} (c : Certificate n) : treeVisits c ≤ nodes c := by
  induction c with
  | arithmetic => rfl
  | logical => rfl
  | ug p ih => simp only [treeVisits,nodes]; omega
  | mp A B p q ihp ihq => simp only [treeVisits,nodes]; split <;> omega

theorem depth_limit {n : ℕ} (c : Certificate n) : treeDepth c ≤ treeVisits c := by
  induction c with
  | arithmetic => rfl
  | logical => rfl
  | ug p ih => simp only [treeVisits,treeDepth]; omega
  | mp A B p q ihp ihq =>
    cases h : resultMatches (check p) (.imp A B) <;> simp [treeDepth,treeVisits,h] <;> omega

theorem tree_exact {n : ℕ} (c : Certificate n) :
    ∀ {F : Original.Syntax n}, check c = some F → treeVisits c = nodes c := by
  induction c with
  | arithmetic => intros; rfl
  | logical => intros; rfl
  | ug p ih =>
    intro F hc
    cases h : check p with
    | none => simp [check,h] at hc
    | some G => simp [treeVisits,nodes,ih h]
  | mp A B p q ihp ihq =>
    intro F hc
    cases h : resultMatches (check p) (.imp A B) with
    | false => simp [check,h] at hc
    | true =>
      have hq : resultMatches (check q) A = true := by
        cases hq : resultMatches (check q) A with
        | false => simp [check,h,hq] at hc
        | true => rfl
      have hp := (resultMatches_correct _ _).mp h
      have hm := (resultMatches_correct _ _).mp hq
      simp [treeVisits,nodes,h,ihp hp,ihq hm]

/-- Malformed targets skip proof processing. Malformed or noncanonical proof
codes can spend parser visits but never enter the typed proof checker. -/
structure Bill where
  parser : ℕ
  checker : ℕ
  depth : ℕ
  deriving DecidableEq

def bill (n f k : ℕ) : Bill :=
  match Numeric.formulaDecode n f with
  | none => ⟨0,0,0⟩
  | some _ =>
    match Numeric.unpackFields k with
    | none => ⟨0,0,0⟩
    | some xs =>
      let work := parseVisits xs.length n xs
      match Numeric.decode n k with
      | none => ⟨work,0,0⟩
      | some c => ⟨work,treeVisits c,treeDepth c⟩

/-- Complete consumption and both canonical re-encoding gates from Numeric.decode. -/
def finishParse {n : ℕ} (k : ℕ) (xs : List ℕ) : Option (Certificate n × List ℕ) → Option (Certificate n)
  | some (c,[]) =>
    if Numeric.encodeList c = xs then
      if Numeric.encode c = k then some c else none
    else none
  | _ => none

theorem finishParse_spec (n k : ℕ) (xs : List ℕ) (hx : Numeric.unpackFields k = some xs) :
    finishParse k xs (Numeric.parse xs.length n xs) = Numeric.decode n k := by
  cases hp : Numeric.parse xs.length n xs with
  | none => simp [finishParse,Numeric.decode,Numeric.decodeList,hx,hp]
  | some z =>
    rcases z with ⟨c,rest⟩
    cases rest with
    | nil =>
      by_cases hc : Numeric.encodeList c = xs <;> simp [finishParse,Numeric.decode,Numeric.decodeList,hx,hp,hc]
    | cons a tail => simp [finishParse,Numeric.decode,Numeric.decodeList,hx,hp]

/-- The instrumented public call computes its answer and all charges together. -/
def observed (n f k : ℕ) : Bool × Bill :=
  match Numeric.formulaDecode n f with
  | none => (false,⟨0,0,0⟩)
  | some A =>
    match Numeric.unpackFields k with
    | none => (false,⟨0,0,0⟩)
    | some xs =>
      let result := measuredParse xs.length n xs
      match finishParse k xs result.1 with
      | none => (false,⟨result.2,0,0⟩)
      | some c =>
        let checked := measuredCheck c
        (resultMatches checked.1 (PsCalculus.expand A),⟨result.2,checked.2.1,checked.2.2⟩)

theorem observed_spec (n f k : ℕ) : observed n f k = (ProofSearch.accept (n,f) k,bill n f k) := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [observed,bill,ProofSearch.accept,Numeric.verifyCode,hf]
  | some A =>
    cases hx : Numeric.unpackFields k with
    | none => simp [observed,bill,ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,
        Numeric.decode,resultMatches,hf,hx]
    | some xs =>
      have he := finishParse_spec n k xs hx
      cases hd : Numeric.decode n k <;>
        simp [observed,bill,ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,hf,hx,
          measuredParse_spec,he,hd,measuredCheck_spec,resultMatches]


theorem decoded_word {n k : ℕ} {c : Certificate n} (hd : Numeric.decode n k = some c) :
    Bounds.wordLength k = (Numeric.encodeList c).length := by
  rw [← Numeric.decode_sound n k c hd]
  simp [Bounds.wordLength,Numeric.encode,Numeric.unpackFields_pack]

theorem bill_limit (n f k : ℕ) :
    (bill n f k).parser ≤ Bounds.wordLength k + 1 ∧
    (bill n f k).checker ≤ Bounds.wordLength k ∧
    (bill n f k).depth ≤ (bill n f k).checker := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [bill,hf]
  | some A =>
    cases hx : Numeric.unpackFields k with
    | none => simp [bill,hf,hx]
    | some xs =>
      have hw : Bounds.wordLength k = xs.length := by simp [Bounds.wordLength,hx]
      have hparse := parse_limit xs.length n xs
      cases hd : Numeric.decode n k with
      | none => simp [bill,hf,hx,hd,hw,hparse]
      | some c =>
        have hcheck := (tree_limit c).trans (Numeric.nodes_le_length c)
        rw [← decoded_word hd] at hcheck
        simp only [bill,hf,hx,hd,hw]
        exact ⟨hparse,hcheck.trans hw.le,depth_limit c⟩

theorem encoded_bill {n : ℕ} (A : Original.Syntax n) (c : Certificate n) :
    bill n (Numeric.formulaCode A) (Numeric.encode c) =
      ⟨nodes c,treeVisits c,treeDepth c⟩ := by
  have hx : Numeric.unpackFields (Numeric.encode c) = some (Numeric.encodeList c) :=
    Numeric.unpackFields_pack _
  have hp := parse_encoded c (Numeric.encodeList c).length [] (Numeric.nodes_le_length c)
  rw [List.append_nil] at hp
  simp [bill,Numeric.formulaDecode_code,hx,Numeric.decode_encode,hp]

theorem accepted_exact {n f k : ℕ} (h : ProofSearch.accept (n,f) k = true) :
    ∃ c : Certificate n, Numeric.decode n k = some c ∧
      (bill n f k).parser = nodes c ∧ (bill n f k).checker = nodes c := by
  cases hf : Numeric.formulaDecode n f with
  | none => simp [ProofSearch.accept,Numeric.verifyCode,hf] at h
  | some A =>
    cases hd : Numeric.decode n k with
    | none => simp [ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,resultMatches,hf,hd] at h
    | some c =>
      have hm : resultMatches (check c) (PsCalculus.expand A) = true := by
        simpa [ProofSearch.accept,Numeric.verifyCode,Numeric.checkCode,hf,hd] using h
      have ht := tree_exact c ((resultMatches_correct _ _).mp hm)
      have he := Numeric.decode_sound n k c hd
      have hx : Numeric.unpackFields k = some (Numeric.encodeList c) := by
        rw [← he]; exact Numeric.unpackFields_pack _
      have hp := parse_encoded c (Numeric.encodeList c).length [] (Numeric.nodes_le_length c)
      rw [List.append_nil] at hp
      exact ⟨c,rfl,by simp [bill,hf,hx,hd,hp],by simp [bill,hf,hx,hd,ht]⟩

/-- Totals over the consecutive candidate interval identified by the search trace.
Sequential calls add traversal work and reuse the space for typed proof frames. -/
def totals (q : Bounds.Query) : ℕ → Bill
  | 0 => ⟨0,0,0⟩
  | j+1 =>
    let prev := totals q j
    let charge := bill q.1 q.2 j
    ⟨prev.parser+charge.parser,prev.checker+charge.checker,max prev.depth charge.depth⟩

theorem totals_bound (q : Bounds.Query) (cap c : ℕ) (hc : c ≤ cap) :
    (totals q c).parser ≤ c * (Bounds.wordCap cap + 1) ∧
    (totals q c).checker ≤ c * Bounds.wordCap cap ∧
    (totals q c).depth ≤ Bounds.wordCap cap := by
  induction c with
  | zero => simp [totals]
  | succ c ih =>
    obtain ⟨pa,ch,de⟩ := ih (by omega)
    obtain ⟨pn,cn,dn⟩ := bill_limit q.1 q.2 c
    have hw := Bounds.wordCap_covers cap c (by omega)
    simp only [totals,Nat.succ_mul]
    exact ⟨Nat.add_le_add pa (by omega),Nat.add_le_add ch (by omega),max_le de (by omega)⟩

theorem search_bound (q : Bounds.Query) {b c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept q) (SearchCosts.start b) out c v p) :
    (totals q c).parser + (totals q c).checker ≤ c * (2 * Bounds.wordCap (2^b) + 1) ∧
    (totals q c).depth ≤ Bounds.wordCap (2^b) := by
  obtain ⟨hp,ht,hd⟩ := totals_bound q (2^b) c (SearchCosts.start_cost tr).1
  refine ⟨?_,hd⟩
  calc
    _ ≤ c*(Bounds.wordCap (2^b)+1) + c*Bounds.wordCap (2^b) := Nat.add_le_add hp ht
    _ = _ := by ring

/-- The full class budget gives a computable traversal envelope in scope and
target length, also when the target has no proof. -/
def searchEnvelope (p : ℕ × ℕ) : ℕ :=
  Bounds.slots (Bounds.bits p) * (2 * Bounds.prefixBound p + 1)

theorem searchEnvelope_computable : Computable searchEnvelope := by
  have budget : Primrec (fun x : ℕ × ℕ => x.1 * (2*x.2 + 1)) :=
    Primrec.nat_mul.comp Primrec.fst (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
  exact budget.to_comp.comp ((Bounds.slots_primrec.to_comp.comp Bounds.bits_computable).pair
    Bounds.prefixBound_computable)

theorem budget_trace_bound (q : Bounds.Query) (L : ℕ) {c v p : ℕ} {out : Option SearchCosts.Tape}
    (tr : SearchCosts.Trace (ProofSearch.accept q) (SearchCosts.start (Bounds.bits (q.1,L))) out c v p) :
    (totals q c).parser + (totals q c).checker ≤ searchEnvelope (q.1,L) ∧
    (totals q c).depth ≤ Bounds.prefixBound (q.1,L) := by
  obtain ⟨hw,hd⟩ := search_bound q tr
  have hc := (SearchCosts.start_cost tr).1
  unfold searchEnvelope Bounds.prefixBound
  simp only [Bounds.slots_pow]
  exact ⟨hw.trans (Nat.mul_le_mul_right _ hc),hd⟩

def missingBody : ℕ → List ℕ
  | 0 => []
  | d+1 => 3 :: missingBody d

theorem missing_length (d : ℕ) : (missingBody d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

theorem malformed_sharp (d n : ℕ) :
    Numeric.parse d n (missingBody d) = none ∧
    parseVisits d n (missingBody d) = (missingBody d).length + 1 := by
  induction d generalizing n with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨ha,hb⟩ := ih (n+1)
    simp [missingBody,Numeric.parse,parseVisits,ha,hb]; omega

def spine : (d n : ℕ) → Certificate n
  | 0, n => reflexivityCertificate n
  | d+1, n => .ug (spine d (n+1))

theorem spine_profile (d n : ℕ) :
    nodes (spine d n) = d+1 ∧ treeDepth (spine d n) = d+1 ∧
    (Numeric.encodeList (spine d n)).length = d+2 ∧
    ∃ F, check (spine d n) = some F := by
  induction d generalizing n with
  | zero => exact ⟨rfl,rfl,rfl,_,rfl⟩
  | succ d ih =>
    obtain ⟨hn,hh,hl,F,hF⟩ := ih (n+1)
    refine ⟨?_,?_,?_,F.all,?_⟩
    · simp [spine,nodes,hn]; omega
    · simp [spine,treeDepth,hh]; omega
    · simp [spine,Numeric.encodeList,hl]
    · simp [spine,check,hF]

theorem wrong_major_cost (n : ℕ) :
    treeVisits (.mp (reflexivityFormula n) (reflexivityFormula n)
      (reflexivityCertificate n) (reflexivityCertificate n)) = 2 := rfl

theorem accepting_mp_cost (n : ℕ) :
    treeVisits (mpExample n) = 3 ∧ treeDepth (mpExample n) = 2 := by constructor <;> rfl

theorem empty_parse (n : ℕ) : parseVisits 0 n [] = 1 := rfl

end YuTong.Presburger.PsCertificates.VerifierCosts
