module

public import PsCertificateTraversal

/-!
Uniform primitive recursiveness of Ps certificate traversal, with fuel,
scope, and stream all inputs. A finite table is indexed by scope and suffix;
the correctness invariant reserves n + fuel ≤ bound for generalization.
The existing parser, checker, encodings, and axiom predicates are unchanged.
Canonical decoder/checkCode correspondence and arithmetic-truth completeness
are not claimed. Awaiting local Lean compilation and axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace UniformTraversal

abbrev Stream := List ℕ
abbrev Key := ℕ × Stream
abbrev Row := List (Stream × Traversal.Output)
abbrev Table := List (ℕ × Row)

def Suffix (rest code : Stream) : Prop :=
  ∃ pre : Stream, code = pre ++ rest

theorem suffix_refl (code : Stream) : Suffix code code :=
  ⟨[], rfl⟩

theorem suffix_tail (t : ℕ) (tail : Stream) :
    Suffix tail (t :: tail) := ⟨[t], rfl⟩

theorem suffix_trans {a b c : Stream}
    (hab : Suffix a b) (hbc : Suffix b c) : Suffix a c := by
  rcases hab with ⟨p, hp⟩
  rcases hbc with ⟨q, hq⟩
  exact ⟨q ++ p, by rw [hq, hp, List.append_assoc]⟩

theorem suffix_cons {rest code : Stream}
    (h : Suffix rest code) (t : ℕ) : Suffix rest (t :: code) :=
  suffix_trans h (suffix_tail t code)

def suffixes (code : Stream) : List Stream :=
  List.rec (motive := fun _ => List Stream) [[]]
    (fun t tail acc => (t :: tail) :: acc) code

theorem suffixes_self (code : Stream) : code ∈ suffixes code := by
  cases code <;> simp [suffixes]

theorem suffixes_complete {rest code : Stream} (h : Suffix rest code) :
    rest ∈ suffixes code := by
  rcases h with ⟨pre, rfl⟩
  induction pre with
  | nil => exact suffixes_self rest
  | cons t pre ih =>
    change rest ∈ (t :: (pre ++ rest)) :: suffixes (pre ++ rest)
    exact List.mem_cons.mpr (Or.inr ih)

theorem suffixes_primrec : Primrec suffixes := by
  have hs : Primrec₂ (fun (_ : Stream)
      (p : ℕ × Stream × List Stream) =>
        (p.1 :: p.2.1) :: p.2.2) := by
    exact Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_rec Primrec.id (Primrec.const ([[]] : List Stream)) hs

/-- Numeric outputs do not change which suffix the original parser returns. -/
theorem parse_suffix : ∀ (fuel n : ℕ) (xs : Stream) (c : Certificate n) (tail : Stream),
    Numeric.parse fuel n xs = some (c, tail) → Suffix tail xs := by
  intro fuel
  induction fuel with
  | zero => intro n xs c tail h; simp [Numeric.parse] at h
  | succ fuel ih =>
    intro n xs c tail h
    rcases xs with _ | ⟨tag, xs⟩
    · simp [Numeric.parse] at h
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · rcases xs with _ | ⟨w, rest⟩
      · simp [Numeric.parse] at h
      cases hd : Numeric.arithmeticDecode w with
      | none => simp [Numeric.parse, hd] at h
      | some a =>
        have he : (Certificate.arithmetic (n := n) a, rest) = (c, tail) := by
          simpa [Numeric.parse, hd] using h
        have ht : rest = tail := congrArg Prod.snd he
        subst tail
        exact ⟨[0, w], rfl⟩
    · rcases xs with _ | ⟨w, rest⟩
      · simp [Numeric.parse] at h
      cases hd : Numeric.logicalDecode n w with
      | none => simp [Numeric.parse, hd] at h
      | some a =>
        have he : (Certificate.logical a, rest) = (c, tail) := by
          simpa [Numeric.parse, hd] using h
        have ht : rest = tail := congrArg Prod.snd he
        subst tail
        exact ⟨[1, w], rfl⟩
    · rcases xs with _ | ⟨a, xs⟩
      · simp [Numeric.parse] at h
      rcases xs with _ | ⟨b, rest⟩
      · simp [Numeric.parse] at h
      cases ha : Numeric.formulaDecode n a with
      | none => simp [Numeric.parse, ha] at h
      | some A =>
        cases hb : Numeric.formulaDecode n b with
        | none => simp [Numeric.parse, ha, hb] at h
        | some B =>
          cases hp : Numeric.parse fuel n rest with
          | none => simp [Numeric.parse, ha, hb, hp] at h
          | some p =>
            rcases p with ⟨p, mid⟩
            cases hq : Numeric.parse fuel n mid with
            | none => simp [Numeric.parse, ha, hb, hp, hq] at h
            | some q =>
              rcases q with ⟨q, last⟩
              have he : (Certificate.mp A B p q, last) = (c, tail) := by
                simpa [Numeric.parse, ha, hb, hp, hq] using h
              have ht : last = tail := congrArg Prod.snd he
              subst tail
              exact suffix_trans (suffix_trans (ih n mid q last hq) (ih n rest p mid hp))
                ⟨[2, a, b], rfl⟩
    · cases hp : Numeric.parse fuel (n + 1) xs with
      | none => simp [Numeric.parse, hp] at h
      | some p =>
        rcases p with ⟨p, last⟩
        have he : (Certificate.ug p, last) = (c, tail) := by
          simpa [Numeric.parse, hp] using h
        have ht : last = tail := congrArg Prod.snd he
        subst tail
        exact suffix_cons (ih (n + 1) xs p last hp) 3
    · simp [Numeric.parse] at h

theorem traverse_suffix (fuel n k : ℕ) (xs tail : Stream)
    (h : Traversal.traverse fuel n xs = some (k, tail)) : Suffix tail xs := by
  obtain ⟨c, A, hp, _, _⟩ := (Traversal.traverse_some_iff fuel n k xs tail).mp h
  exact parse_suffix fuel n xs c tail hp

/-- Pass a finite parameter through every recursive query. -/
def liftRec {α : Type} (rec : α → Key → Traversal.Output) (a : α) : Traversal.Recursor :=
  fun n xs => rec a (n, xs)

theorem mpContinue_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a (p : Computation.MPTargets × Traversal.Result) =>
      Traversal.mpContinue (liftRec rec a) (scope a, p.1) p.2) := by
  have hq : Primrec (fun p : α × (Computation.MPTargets × Traversal.Result) =>
      rec p.1 (scope p.1, p.2.2.2)) :=
    hr.comp Primrec.fst ((hn.comp Primrec.fst).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have h : Primrec₂ (fun (p : α × (Computation.MPTargets × Traversal.Result))
      (minor : Traversal.Result) => Traversal.mpFinish p.2.1 (p.2.2, minor)) :=
    Traversal.mpFinish_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact Primrec.option_bind hq h

theorem mpStart_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a (p : Stream × Computation.MPTargets) =>
      Traversal.mpStart (liftRec rec a) (scope a, p.1) p.2) := by
  have hq : Primrec (fun p : α × (Stream × Computation.MPTargets) =>
      rec p.1 (scope p.1, p.2.1)) :=
    hr.comp Primrec.fst ((hn.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))
  have h : Primrec₂ (fun (p : α × (Stream × Computation.MPTargets)) (major : Traversal.Result) =>
      Traversal.mpContinue (liftRec rec p.1) (scope p.1, p.2.2) major) :=
    (mpContinue_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact Primrec.option_bind hq h

theorem mpBranch_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a (p : Traversal.MPArgs) => Traversal.mpBranch (liftRec rec a) (scope a) p) := by
  have hq : Primrec (fun p : α × Traversal.MPArgs =>
      Computation.mpTargets (scope p.1) (p.2.1, p.2.2.1)) :=
    Computation.mpTargets_primrec.comp (hn.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have h : Primrec₂ (fun (p : α × Traversal.MPArgs) (targets : Computation.MPTargets) =>
      Traversal.mpStart (liftRec rec p.1) (scope p.1, p.2.2.2) targets) :=
    (mpStart_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
  exact Primrec.option_bind hq h

theorem mpSecond_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a (p : ℕ × Stream) => Traversal.mpSecond (liftRec rec a) (scope a, p.1) p.2) := by
  have h : Primrec₂ (fun (p : α × (ℕ × Stream)) (q : ℕ × Stream) =>
      Traversal.mpBranch (liftRec rec p.1) (scope p.1) (p.2.1, q.1, q.2)) :=
    (mpBranch_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
  exact (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none) h).of_eq
    (fun p => by rcases p with ⟨a, b, xs⟩; cases xs <;> rfl)

theorem mpHeader_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a xs => Traversal.mpHeader (liftRec rec a) (scope a) xs) := by
  have h : Primrec₂ (fun (p : α × Stream) (q : ℕ × Stream) =>
      Traversal.mpSecond (liftRec rec p.1) (scope p.1, q.1) q.2) :=
    (mpSecond_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq
    (fun p => by rcases p with ⟨a, xs⟩; cases xs <;> rfl)

theorem dispatch_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a p => Traversal.dispatch (liftRec rec a) (scope a) p) := by
  have ht : Primrec (fun p : α × (ℕ × Stream) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : α × (ℕ × Stream) => p.2.2) := Primrec.snd.comp Primrec.snd
  have ha := (Traversal.leafBranch_primrec _ WitnessDispatch.arithmeticPacked_primrec).comp
    (hn.comp Primrec.fst) hs
  have hl := (Traversal.leafBranch_primrec _ WitnessDispatch.logicalPacked_primrec).comp
    (hn.comp Primrec.fst) hs
  have hm := (mpHeader_parameterized_primrec rec scope hr hn).comp Primrec.fst hs
  have hu := Traversal.ugBranch_primrec.comp (hn.comp Primrec.fst)
    (hr.comp Primrec.fst ((Primrec.succ.comp (hn.comp Primrec.fst)).pair hs))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ha
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) hl
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) hm
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) hu (Primrec.const none))))

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (scope : α → ℕ)
    (hr : Primrec₂ rec) (hn : Primrec scope) :
    Primrec₂ (fun a xs => Traversal.step (liftRec rec a) (scope a) xs) := by
  have h : Primrec₂ (fun (p : α × Stream) (q : ℕ × Stream) =>
      Traversal.dispatch (liftRec rec p.1) (scope p.1) q) :=
    (dispatch_parameterized_primrec rec scope hr hn).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq
    (fun p => by rcases p with ⟨a, xs⟩; cases xs <;> rfl)

theorem keyStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Traversal.Output) (hr : Primrec₂ rec) :
    Primrec₂ (fun a (key : Key) => Traversal.step (liftRec rec a) key.1 key.2) := by
  have hrec : Primrec₂ (fun (p : α × ℕ) (key : Key) => rec p.1 key) :=
    hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hs : Primrec₂ (fun (p : α × ℕ) (xs : Stream) =>
      Traversal.step (liftRec (fun (q : α × ℕ) (key : Key) => rec q.1 key) p) p.2 xs) :=
    step_parameterized_primrec (fun (p : α × ℕ) (key : Key) => rec p.1 key)
      (fun p => p.2) hrec Primrec.snd
  have hargs : Primrec (fun p : α × Key => ((p.1, p.2.1), p.2.2)) :=
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)
  have hout : Primrec (fun p : α × Key =>
      Traversal.step
        (liftRec (fun (q : α × ℕ) (key : Key) => rec q.1 key) (p.1, p.2.1))
        p.2.1 p.2.2) := Primrec.comp hs hargs
  change Primrec (fun p : α × Key => Traversal.step (liftRec rec p.1) p.2.1 p.2.2)
  exact hout.of_eq (fun _ => rfl)

/-- Finite lookup over suffixes; missing keys represent failed parses. -/
def rowLookup (row : Row) (xs : Stream) : Traversal.Output :=
  row.foldr (fun p answer => if p.1 = xs then p.2 else answer) none

def scopeLookup (table : Table) (n : ℕ) : Row :=
  table.foldr (fun p answer => if p.1 = n then p.2 else answer) []

def tableLookup (table : Table) (key : Key) : Traversal.Output :=
  rowLookup (scopeLookup table key.1) key.2

theorem rowLookup_primrec : Primrec₂ rowLookup := by
  have hs : Primrec₂ (fun (a : Row × Stream)
      (p : (Stream × Traversal.Output) × Traversal.Output) =>
        if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : Traversal.Output)) hs

theorem scopeLookup_primrec : Primrec₂ scopeLookup := by
  have hs : Primrec₂ (fun (a : Table × ℕ) (p : (ℕ × Row) × Row) =>
      if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([] : Row)) hs

theorem tableLookup_primrec : Primrec₂ tableLookup :=
  rowLookup_primrec.comp
    (scopeLookup_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem rowLookup_map (streams : List Stream) (f : Stream → Traversal.Output)
    (xs : Stream) (h : xs ∈ streams) :
    rowLookup (streams.map (fun s => (s, f s))) xs = f xs := by
  induction streams generalizing xs with
  | nil => simp at h
  | cons s streams ih =>
    by_cases hs : s = xs
    · subst s
      simp [rowLookup]
    · have hx : xs ∈ streams := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hs he.symm)
        · exact hm
      simpa [rowLookup, hs] using ih xs hx

theorem scopeLookup_map (scopes : List ℕ) (f : ℕ → Row)
    (n : ℕ) (h : n ∈ scopes) :
    scopeLookup (scopes.map (fun k => (k, f k))) n = f n := by
  induction scopes generalizing n with
  | nil => simp at h
  | cons k scopes ih =>
    by_cases hk : k = n
    · subst k
      simp [scopeLookup]
    · have hn : n ∈ scopes := by
        rcases List.mem_cons.mp h with he | hm
        · exact False.elim (hk he.symm)
        · exact hm
      simpa [scopeLookup, hk] using ih n hn

/-- Store one additional fuel stage at every bounded scope and root suffix. -/
def tableUpdate (p : ℕ × Stream) (table : Table) : Table :=
  (List.range (p.1 + 1)).map (fun n =>
    (n, (suffixes p.2).map (fun xs =>
      (xs, Traversal.step (liftRec tableLookup table) n xs))))

theorem tableUpdate_primrec : Primrec₂ tableUpdate := by
  have hr : Primrec₂ (fun (a : (ℕ × Stream) × Table) key => tableLookup a.2 key) :=
    tableLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := keyStep_parameterized_primrec
    (fun (a : (ℕ × Stream) × Table) key => tableLookup a.2 key) hr
  have hrow : Primrec₂ (fun (a : (ℕ × Stream) × Table) (n : ℕ) =>
      (suffixes a.1.2).map (fun xs =>
        (xs, Traversal.step (liftRec tableLookup a.2) n xs))) := by
    exact Primrec.list_map
      (suffixes_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.pair (hs.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.pair hrow)

def table (fuel bound : ℕ) (root : Stream) : Table :=
  Nat.rec (motive := fun _ => Table) []
    (fun _ previous => tableUpdate (bound, root) previous) fuel

theorem table_primrec : Primrec₂ (fun (p : ℕ × Stream) fuel => table fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × Stream) (r : ℕ × Table) => tableUpdate p r.2) :=
    tableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : Table)) hs

/-- Modus ponens only queries the input and a suffix returned by its first child. -/
theorem mpBranch_agrees (f g : Traversal.Recursor) (n : ℕ) (root xs : Stream) (a b : ℕ)
    (hlookup : ∀ s, Suffix s root → f n s = g n s)
    (hresult : ∀ s k tail, g n s = some (k, tail) → Suffix tail s)
    (hxs : Suffix xs root) :
    Traversal.mpBranch f n (a, b, xs) = Traversal.mpBranch g n (a, b, xs) := by
  unfold Traversal.mpBranch
  cases ht : Computation.mpTargets n (a, b) with
  | none => rfl
  | some targets =>
    change (f n xs).bind (fun major =>
      (f n major.2).bind (fun minor => Traversal.mpFinish targets (major, minor))) =
      (g n xs).bind (fun major =>
      (g n major.2).bind (fun minor => Traversal.mpFinish targets (major, minor)))
    rw [hlookup xs hxs]
    cases hd : g n xs with
    | none => rfl
    | some p =>
      have htail : Suffix p.2 root := suffix_trans (hresult xs p.1 p.2 hd) hxs
      change (f n p.2).bind (fun minor => Traversal.mpFinish targets (p, minor)) =
        (g n p.2).bind (fun minor => Traversal.mpFinish targets (p, minor))
      rw [hlookup p.2 htail]

theorem step_table_correct (fuel bound n : ℕ) (root xs : Stream) (previous : Table)
    (hlookup : ∀ m s, m + fuel ≤ bound → Suffix s root →
      tableLookup previous (m, s) = Traversal.traverse fuel m s)
    (hn : n + (fuel + 1) ≤ bound) (hxs : Suffix xs root) :
    Traversal.step (liftRec tableLookup previous) n xs = Traversal.traverse (fuel + 1) n xs := by
  change Traversal.step (liftRec tableLookup previous) n xs =
    Traversal.step (Traversal.traverse fuel) n xs
  cases xs with
  | nil => rfl
  | cons tag tail =>
    have htail : Suffix tail root := suffix_trans (suffix_tail tag tail) hxs
    have hsame : n + fuel ≤ bound := by omega
    have hnext : (n + 1) + fuel ≤ bound := by omega
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · rfl
    · rfl
    · cases tail with
      | nil => rfl
      | cons a tail =>
        cases tail with
        | nil => rfl
        | cons b rest =>
          have hrest : Suffix rest root := suffix_trans ⟨[a, b], rfl⟩ htail
          change Traversal.mpBranch (liftRec tableLookup previous) n (a, b, rest) =
            Traversal.mpBranch (Traversal.traverse fuel) n (a, b, rest)
          exact mpBranch_agrees _ _ n root rest a b
            (fun s hs => hlookup n s hsame hs)
            (fun s k last hd => traverse_suffix fuel n k s last hd) hrest
    · change Traversal.ugBranch n (tableLookup previous (n + 1, tail)) =
        Traversal.ugBranch n (Traversal.traverse fuel (n + 1) tail)
      rw [hlookup (n + 1) tail hnext htail]
    · simp [Traversal.step, Traversal.dispatch]

theorem table_correct (fuel bound : ℕ) (root : Stream) (n : ℕ) (xs : Stream)
    (hn : n + fuel ≤ bound) (hxs : Suffix xs root) :
    tableLookup (table fuel bound root) (n, xs) = Traversal.traverse fuel n xs := by
  induction fuel generalizing n xs with
  | zero => rfl
  | succ fuel ih =>
    change tableLookup (tableUpdate (bound, root) (table fuel bound root)) (n, xs) = _
    have hmem : n ∈ List.range (bound + 1) := List.mem_range.mpr (by omega)
    simp only [tableLookup, tableUpdate]
    rw [scopeLookup_map _ _ n hmem]
    rw [rowLookup_map _ _ xs (suffixes_complete hxs)]
    exact step_table_correct fuel bound n root xs (table fuel bound root)
      (fun m s hm hs => ih m s hm hs) hn hxs

/-- The scope budget includes every increase along a fuel-bounded ug chain. -/
def uniform (p : ℕ × ℕ × Stream) : Traversal.Output :=
  tableLookup (table p.1 (p.2.1 + p.1) p.2.2) p.2

theorem uniform_primrec : Primrec uniform := by
  have hp : Primrec (fun p : ℕ × ℕ × Stream => (p.2.1 + p.1, p.2.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair
      (Primrec.snd.comp Primrec.snd)
  exact tableLookup_primrec.comp (table_primrec.comp hp Primrec.fst) Primrec.snd

theorem uniform_correct (p : ℕ × ℕ × Stream) :
    uniform p = Traversal.traverse p.1 p.2.1 p.2.2 :=
  table_correct p.1 (p.2.1 + p.1) p.2.2 p.2.1 p.2.2 (Nat.le_refl _) (suffix_refl p.2.2)

/-- Fuel, scope and the entire stream are arguments of this single PR function. -/
theorem traverse_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × Stream => Traversal.traverse p.1 p.2.1 p.2.2) :=
  uniform_primrec.of_eq uniform_correct

theorem traverse_uniform_computable :
    Computable (fun p : ℕ × ℕ × Stream => Traversal.traverse p.1 p.2.1 p.2.2) :=
  traverse_uniform_primrec.to_comp

theorem checkedParse_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × Stream => Traversal.checkedParse (Numeric.parse p.1 p.2.1 p.2.2)) :=
  traverse_uniform_primrec.of_eq (fun p => Traversal.traverse_spec p.1 p.2.1 p.2.2)

theorem boundedRun_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × Stream => Traversal.boundedRun p.1 p.2.1 p.2.2) :=
  Traversal.finish_primrec.comp traverse_uniform_primrec

theorem boundedRun_uniform_computable :
    Computable (fun p : ℕ × ℕ × Stream => Traversal.boundedRun p.1 p.2.1 p.2.2) :=
  boundedRun_uniform_primrec.to_comp

theorem boundedPacked_uniform_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => Traversal.boundedPacked p.1 p.2.1 p.2.2) := by
  have h : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (xs : Stream) =>
      Traversal.boundedRun p.1 p.2.1 xs) :=
    boundedRun_uniform_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.option_bind
    (Numeric.unpackFields_primrec.comp (Primrec.snd.comp Primrec.snd)) h

theorem boundedPacked_uniform_computable :
    Computable (fun p : ℕ × ℕ × ℕ => Traversal.boundedPacked p.1 p.2.1 p.2.2) :=
  boundedPacked_uniform_primrec.to_comp

theorem run_primrec : Primrec₂ Traversal.run :=
  Traversal.finish_primrec.comp (traverse_uniform_primrec.comp
    ((Primrec.list_length.comp Primrec.snd).pair Primrec.id))

theorem run_computable : Computable₂ Traversal.run := run_primrec.to_comp

theorem packedRun_primrec : Primrec₂ Traversal.packedRun := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) (xs : Stream) => Traversal.run p.1 xs) :=
    run_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (Numeric.unpackFields_primrec.comp Primrec.snd) h

theorem packedRun_computable : Computable₂ Traversal.packedRun := packedRun_primrec.to_comp

/-- Numeric comparison with an already encoded target, without target expansion. -/
def accepts (n : ℕ) (p : ℕ × ℕ) : Bool :=
  Computation.matchNumber (Traversal.packedRun n p.1) p.2

theorem accepts_primrec : Primrec₂ accepts :=
  Computation.matchNumber_primrec.comp
    (packedRun_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem accepts_computable : Computable₂ accepts := accepts_primrec.to_comp

theorem accepts_iff (n k target : ℕ) :
    accepts n (k, target) = true ↔ Traversal.packedRun n k = some target := by
  cases h : Traversal.packedRun n k with
  | none => simp [accepts, Computation.matchNumber, h]
  | some result => simp [accepts, Computation.matchNumber, h]

theorem accepts_derives {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : accepts n (k, Numeric.formulaCode A) = true) :
    PsCalculus.Derives PsCalculus.PsTheory A :=
  Traversal.packedRun_derives k A ((accepts_iff n k (Numeric.formulaCode A)).mp h)

theorem accepts_valid {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : accepts n (k, Numeric.formulaCode A) = true) : PsLogic.Valid A :=
  PsCalculus.derives_sound PsCalculus.psTheory_valid (accepts_derives k A h)

theorem accepts_iff_derives {n : ℕ} (A : Original.Syntax n) :
    (∃ k, accepts n (k, Numeric.formulaCode A) = true) ↔
      PsCalculus.Derives PsCalculus.PsTheory A := by
  simp only [accepts_iff]
  exact Traversal.packedRun_iff_derives A

/-- The new table evaluator also returns the exact original parser/checker suffix. -/
theorem uniform_spec (fuel n : ℕ) (xs : Stream) :
    uniform (fuel, n, xs) = Traversal.checkedParse (Numeric.parse fuel n xs) := by
  rw [uniform_correct, Traversal.traverse_spec]

theorem uniform_encode {n : ℕ} (c : Certificate n) (fuel : ℕ) (rest : Stream)
    (hf : nodes c ≤ fuel) :
    uniform (fuel, n, Numeric.encodeList c ++ rest) =
      (check c).map (fun A => (Numeric.formulaCode A, rest)) := by
  rw [uniform_correct, Traversal.traverse_encode c fuel rest hf]

theorem uniform_zero (n : ℕ) (xs : Stream) : uniform (0, n, xs) = none := by
  rw [uniform_correct]
  rfl

theorem uniform_empty (fuel n : ℕ) : uniform (fuel, n, []) = none := by
  rw [uniform_correct, Traversal.traverse_empty]

theorem uniform_unknown (fuel n tag : ℕ) (xs : Stream) :
    uniform (fuel + 1, n, (tag + 4) :: xs) = none := by
  rw [uniform_correct, Traversal.traverse_unknown]

theorem uniform_rejects_invalid_certificate {n : ℕ} (c : Certificate n)
    (hc : check c = none) (fuel : ℕ) (rest : Stream) (hf : nodes c ≤ fuel) :
    uniform (fuel, n, Numeric.encodeList c ++ rest) = none := by
  rw [uniform_correct]
  exact Traversal.rejected_certificate c hc fuel rest hf

theorem accepts_reflexivity (n : ℕ) :
    accepts n (Numeric.encode (reflexivityCertificate n),
      Numeric.formulaCode (PsCalculus.expand (reflexivityFormula n))) = true := by
  apply (accepts_iff _ _ _).mpr
  rw [Traversal.packedRun_encode]
  rfl

theorem accepts_closed_reflexivity :
    accepts 0 (Numeric.encode (reflexivityCertificate 0),
      Numeric.formulaCode (PsCalculus.expand (reflexivityFormula 0))) = true :=
  accepts_reflexivity 0

theorem accepts_mp_example (n : ℕ) :
    accepts n (Numeric.encode (mpExample n),
      Numeric.formulaCode (PsCalculus.expand (.imp (reflexivityFormula n) (reflexivityFormula n)))) = true := by
  apply (accepts_iff _ _ _).mpr
  rw [Traversal.packedRun_encode]
  rfl

theorem accepts_nested_generalization (n : ℕ) :
    accepts n (Numeric.encode (Certificate.ug (Certificate.ug (reflexivityCertificate (n + 1 + 1)))),
      Numeric.formulaCode (.all (.all (PsCalculus.expand (reflexivityFormula (n + 1 + 1)))))) = true := by
  apply (accepts_iff _ _ _).mpr
  rw [Traversal.packedRun_encode]
  rfl

theorem packedRun_rejects_vacuous_p8 (n : ℕ) :
    Traversal.packedRun n (Numeric.encode (Certificate.arithmetic (n := n) (.p8 0 (.eq .zero .zero)))) = none := by
  rw [Traversal.packedRun_encode]
  rfl

theorem packedRun_rejects_invalid_ug (n : ℕ) :
    Traversal.packedRun n (Numeric.encode (Certificate.ug (n := n) (Certificate.arithmetic (.p8 0 (.eq .zero .zero))))) = none := by
  rw [Traversal.packedRun_encode]
  rfl

theorem packedRun_rejects_invalid_mp (n : ℕ) :
    Traversal.packedRun n (Numeric.encode (Certificate.mp (reflexivityFormula n) (reflexivityFormula n)
      (reflexivityCertificate n) (reflexivityCertificate n))) = none := by
  rw [Traversal.packedRun_encode]
  rfl

end UniformTraversal
end PsCertificates
end YuTong.Presburger
