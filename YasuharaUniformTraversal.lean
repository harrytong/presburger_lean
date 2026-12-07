module

public import YasuharaUniformBranches
public import YasuharaBoundedTraversal

/-!
Joint fuel/scope classification of the existing left-first Yasuhara traversal.
A finite scope-and-suffix table implements recursive descent. Typed correctness
is exact at every fuel, including failure. This is one advance, not finish.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaUniformTraversal

abbrev Result := YasuharaUniformBranches.ResultCode
abbrev Output := Option Result
abbrev Key := ℕ × TermTokens
abbrev Recursor := Key → Output
abbrev PairData := TermTokens × TermTokens × TermTokens
abbrev Row := List (TermTokens × Output)
abbrev Table := List (ℕ × Row)

/-- The third field retains the suffix starting at the right child. -/
def readPair (n : ℕ) (xs : TermTokens) : Option PairData :=
  (parseCoreFromInput n xs).bind (fun a =>
    (parseCoreFromInput n a.2).map (fun b => (a.1,b.1,a.2)))

theorem readPair_primrec : Primrec₂ readPair := by
  have hb : Primrec₂ (fun (p : (ℕ × TermTokens) × TermTokenPair)
      (b : TermTokenPair) => (p.2.1,b.1,p.2.2)) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have ha : Primrec₂ (fun (p : ℕ × TermTokens) (a : TermTokenPair) =>
      (parseCoreFromInput p.1 a.2).map (fun b => (a.1,b.1,a.2))) :=
    Primrec.option_map
      (parseCoreFromInput_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hb
  exact Primrec.option_bind parseCoreFromInput_primrec ha

theorem readPair_encode {n : ℕ} (p q : Formula n) (rest : TermTokens) :
    readPair n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) =
      some (CoreTranslation.encodeCore p,CoreTranslation.encodeCore q,CoreTranslation.encodeCore q ++ rest) := by
  unfold readPair
  rw [parseCoreFromInput_encode]
  change (parseCoreFromInput n (CoreTranslation.encodeCore q ++ rest)).map _ = _
  rw [parseCoreFromInput_encode]
  rfl

theorem readPair_suffix (n : ℕ) (xs : TermTokens) (p : PairData)
    (h : readPair n xs = some p) : TokenSuffix p.2.2 xs := by
  unfold readPair at h
  cases ha : parseCoreFromInput n xs with
  | none => simp [ha] at h
  | some a =>
    rcases a with ⟨a,mid⟩
    cases hb : parseCoreFromInput n mid with
    | none => simp [ha,hb] at h
    | some b =>
      have he : (a,b.1,mid) = p := by simpa [ha,hb] using h
      subst p
      exact parseCoreTokens_suffix (xs.length+1) n xs a mid ha

def continueRight (op : Yasuhara.Iteration.Binary) (rec : Recursor) (n : ℕ)
    (p : PairData) : Result → Output :=
  Sum.elim (fun a => (rec (n,p.2.2)).map (YasuharaUniformBranches.rightData op p.1 a))
    (fun g => some (.inr (YasuharaUniformBranches.formulaTokens op g p.2.1)))

def binaryScan (op : Yasuhara.Iteration.Binary) (rec : Recursor) (n : ℕ) (xs : TermTokens) : Output :=
  (readPair n xs).bind (fun p => (rec (n,xs)).bind (continueRight op rec n p))

/-- The recursive right call is absent when the left result is reduced. -/
theorem continueRight_reduced (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (n : ℕ) (p : PairData) (g : TermTokens) :
    continueRight op rec n p (.inr g) = some (.inr (YasuharaUniformBranches.formulaTokens op g p.2.1)) := rfl

theorem continueRight_parameterized_primrec {α : Type} [Primcodable α]
    (op : Yasuhara.Iteration.Binary) (scope : α → ℕ) (rec : α → Key → Output)
    (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun (a : α × PairData) r => continueRight op (rec a.1) (scope a.1) a.2 r) := by
  have hl : Primrec₂ (fun (a : α × PairData) (u : TermTokens) =>
      (rec a.1 (scope a.1,a.2.2.2)).map (YasuharaUniformBranches.rightData op a.2.1 u)) := by
    have hrec : Primrec (fun a : (α × PairData) × TermTokens =>
        rec a.1.1 (scope a.1.1,a.1.2.2.2)) :=
      hr.comp (Primrec.fst.comp Primrec.fst)
        ((hn.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have hm : Primrec₂ (fun (a : (α × PairData) × TermTokens) r =>
        YasuharaUniformBranches.rightData op a.1.2.1 a.2 r) :=
      (YasuharaUniformBranches.rightData_primrec op).comp
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)) Primrec.snd
    exact Primrec.option_map hrec hm
  have hh : Primrec₂ (fun (a : α × PairData) (g : TermTokens) =>
      some (Sum.inr (YasuharaUniformBranches.formulaTokens op g a.2.2.1) : Result)) :=
    Primrec.option_some.comp (sumRight_primrec.comp
      ((YasuharaUniformBranches.formulaTokens_primrec op).comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  exact YasuharaStep3Computability.sumDispatch_primrec _ _ hl hh

theorem binaryScan_parameterized_primrec {α : Type} [Primcodable α]
    (op : Yasuhara.Iteration.Binary) (scope : α → ℕ) (rec : α → Key → Output)
    (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a xs => binaryScan op (rec a) (scope a) xs) := by
  have hc := continueRight_parameterized_primrec op scope rec hn hr
  have hb : Primrec₂ (fun (a : α × TermTokens) (p : PairData) =>
      (rec a.1 (scope a.1,a.2)).bind (continueRight op (rec a.1) (scope a.1) p)) := by
    have hrec : Primrec (fun a : (α × TermTokens) × PairData =>
        rec a.1.1 (scope a.1.1,a.1.2)) :=
      hr.comp (Primrec.fst.comp Primrec.fst)
        ((hn.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
    exact Primrec.option_bind hrec
      (hc.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.option_bind (readPair_primrec.comp (hn.comp Primrec.fst) Primrec.snd) hb

/-- Only the leading formula is inspected here; public wrappers validate the entire input. -/
def leaf (n : ℕ) (xs : TermTokens) : Output :=
  (parseCoreFromInput n xs).bind (fun p => (YasuharaUniformBranches.validateQF n p.1).map Sum.inl)

theorem leaf_primrec : Primrec₂ leaf := by
  have h : Primrec₂ (fun (a : ℕ × TermTokens) (p : TermTokenPair) =>
      (YasuharaUniformBranches.validateQF a.1 p.1).map (Sum.inl : TermTokens → Result)) :=
    (Primrec.option_map₁ sumLeft_primrec).comp
      (YasuharaUniformBranches.validateQF_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_bind parseCoreFromInput_primrec h

def headStep (n : ℕ) (rec : Recursor) (p : Encoding.Token × TermTokens) : Output :=
  if p.1 = .neg then (rec (n,p.2)).map YasuharaUniformBranches.negData
  else if p.1 = .conj then binaryScan .conj rec n p.2
  else if p.1 = .disj then binaryScan .disj rec n p.2
  else if p.1 = .imp then binaryScan .imp rec n p.2
  else if p.1 = .iff then binaryScan .iff rec n p.2
  else if p.1 = .ex then (rec (n+1,p.2)).bind (YasuharaUniformBranches.exData n)
  else if p.1 = .all then (rec (n+1,p.2)).bind (YasuharaUniformBranches.allData n)
  else leaf n (p.1 :: p.2)

def step (n : ℕ) (rec : Recursor) (xs : TermTokens) : Output :=
  List.casesOn xs none (fun t tail => headStep n rec (t,tail))

def approx : ℕ → ℕ → TermTokens → Output
  | 0, _, _ => none
  | fuel+1, n, xs => step n (fun key => approx fuel key.1 key.2) xs

theorem headStep_parameterized_primrec {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → Key → Output) (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a p => headStep (scope a) (rec a) p) := by
  have ht : Primrec (fun a : α × (Encoding.Token × TermTokens) => a.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun a : α × (Encoding.Token × TermTokens) => a.2.2) := Primrec.snd.comp Primrec.snd
  have hs : Primrec (fun a : α × (Encoding.Token × TermTokens) => scope a.1) := hn.comp Primrec.fst
  have same := hr.comp Primrec.fst (hs.pair hx)
  have next := hr.comp Primrec.fst ((Primrec.succ.comp hs).pair hx)
  have he : Primrec (fun a : α × (Encoding.Token × TermTokens) =>
      (rec a.1 (scope a.1+1,a.2.2)).bind (YasuharaUniformBranches.exData (scope a.1))) :=
    Primrec.option_bind next (YasuharaUniformBranches.exData_primrec.comp (hs.comp Primrec.fst) Primrec.snd)
  have ha : Primrec (fun a : α × (Encoding.Token × TermTokens) =>
      (rec a.1 (scope a.1+1,a.2.2)).bind (YasuharaUniformBranches.allData (scope a.1))) :=
    Primrec.option_bind next (YasuharaUniformBranches.allData_primrec.comp (hs.comp Primrec.fst) Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg))
    ((Primrec.option_map₁ YasuharaUniformBranches.negData_primrec).comp same) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
    ((binaryScan_parameterized_primrec .conj scope rec hn hr).comp Primrec.fst hx) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
    ((binaryScan_parameterized_primrec .disj scope rec hn hr).comp Primrec.fst hx) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.imp))
    ((binaryScan_parameterized_primrec .imp scope rec hn hr).comp Primrec.fst hx) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.iff))
    ((binaryScan_parameterized_primrec .iff scope rec hn hr).comp Primrec.fst hx) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.ex))
    (he) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.all))
    (ha) (leaf_primrec.comp hs (Primrec.list_cons.comp ht hx))))))))

theorem step_parameterized_primrec {α : Type} [Primcodable α]
    (scope : α → ℕ) (rec : α → Key → Output) (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a xs => step (scope a) (rec a) xs) :=
  Primrec.list_casesOn Primrec.snd (Primrec.const none)
    ((headStep_parameterized_primrec scope rec hn hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem keyStep_parameterized_primrec {α : Type} [Primcodable α]
    (rec : α → Key → Output) (hr : Primrec₂ rec) :
    Primrec₂ (fun (a : α) (key : Key) => step key.1 (rec a) key.2) := by
  have hrec : Primrec₂ (fun (a : α × ℕ) (key : Key) => rec a.1 key) :=
    hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  -- Infer the supplied theorem first, before comparing its step expression.
  have hs := step_parameterized_primrec (fun a : α × ℕ => a.2)
    (fun (a : α × ℕ) (key : Key) => rec a.1 key) Primrec.snd hrec
  have hargs : Primrec (fun p : α × Key => ((p.1,p.2.1),p.2.2)) :=
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)
  have hout := Primrec.comp hs hargs
  -- An explicit pointwise equality keeps step opaque during composition.
  change Primrec (fun p : α × Key => step p.2.1 (rec p.1) p.2.2)
  exact Primrec.of_eq hout (fun p => rfl)

/-- Finite lookup over tokenSuffixes; missing keys represent failed parses. -/
def rowLookup (row : Row) (xs : TermTokens) : Output :=
  row.foldr (fun p answer => if p.1 = xs then p.2 else answer) none

def scopeLookup (table : Table) (n : ℕ) : Row :=
  table.foldr (fun p answer => if p.1 = n then p.2 else answer) []

def tableLookup (table : Table) (key : Key) : Output :=
  rowLookup (scopeLookup table key.1) key.2

theorem rowLookup_primrec : Primrec₂ rowLookup := by
  have hs : Primrec₂ (fun (a : Row × TermTokens)
      (p : (TermTokens × Output) × Output) =>
        if p.1.1 = a.2 then p.1.2 else p.2) := by
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const (none : Output)) hs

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

theorem rowLookup_map (streams : List TermTokens) (f : TermTokens → Output)
    (xs : TermTokens) (h : xs ∈ streams) :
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
def tableUpdate (p : ℕ × TermTokens) (table : Table) : Table :=
  (List.range (p.1 + 1)).map (fun n =>
    (n, (tokenSuffixes p.2).map (fun xs =>
      (xs, step n (tableLookup table) xs))))

theorem tableUpdate_primrec : Primrec₂ tableUpdate := by
  have hr : Primrec₂ (fun (a : (ℕ × TermTokens) × Table) (key : Key) => tableLookup a.2 key) :=
    tableLookup_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := keyStep_parameterized_primrec
    (fun (a : (ℕ × TermTokens) × Table) (key : Key) => tableLookup a.2 key) hr
  have hargs : Primrec (fun p : (((ℕ × TermTokens) × Table) × ℕ) × TermTokens =>
      (p.1.1,(p.1.2,p.2))) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hvalue := Primrec.comp hs hargs
  have hcell : Primrec (fun p : (((ℕ × TermTokens) × Table) × ℕ) × TermTokens =>
      (p.2,step p.1.2 (tableLookup p.1.1.2) p.2)) :=
    Primrec.of_eq (Primrec.snd.pair hvalue) (fun p => rfl)
  have hsuffix : Primrec (fun p : ((ℕ × TermTokens) × Table) × ℕ => tokenSuffixes p.1.1.2) :=
    tokenSuffixes_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hcellCurried : Primrec₂ (fun (p : ((ℕ × TermTokens) × Table) × ℕ) (xs : TermTokens) =>
      (xs,step p.2 (tableLookup p.1.2) xs)) := hcell
  have hrow := Primrec.list_map hsuffix hcellCurried
  have hentry : Primrec (fun p : ((ℕ × TermTokens) × Table) × ℕ =>
      (p.2,(tokenSuffixes p.1.1.2).map (fun xs => (xs,step p.2 (tableLookup p.1.2) xs)))) :=
    Primrec.of_eq (Primrec.snd.pair hrow) (fun p => rfl)
  have hrange : Primrec (fun p : (ℕ × TermTokens) × Table => List.range (p.1.1+1)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
  have hentryCurried : Primrec₂ (fun (p : (ℕ × TermTokens) × Table) (n : ℕ) =>
      (n,(tokenSuffixes p.1.2).map (fun xs => (xs,step n (tableLookup p.2) xs)))) := hentry
  have hout := Primrec.list_map hrange hentryCurried
  change Primrec (fun p : (ℕ × TermTokens) × Table => tableUpdate p.1 p.2)
  exact Primrec.of_eq hout (fun p => rfl)

def table (fuel bound : ℕ) (root : TermTokens) : Table :=
  Nat.rec (motive := fun _ => Table) []
    (fun _ previous => tableUpdate (bound, root) previous) fuel

theorem table_primrec : Primrec₂ (fun (p : ℕ × TermTokens) fuel => table fuel p.1 p.2) := by
  have hs : Primrec₂ (fun (p : ℕ × TermTokens) (r : ℕ × Table) => tableUpdate p r.2) :=
    tableUpdate_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec (Primrec.const ([] : Table)) hs

theorem binaryScan_ext (op : Yasuhara.Iteration.Binary) (f g : Recursor)
    (n : ℕ) (root xs : TermTokens) (hx : TokenSuffix xs root)
    (h : ∀ s, TokenSuffix s root → f (n,s) = g (n,s)) :
    binaryScan op f n xs = binaryScan op g n xs := by
  unfold binaryScan
  cases hp : readPair n xs with
  | none => rfl
  | some p =>
    change (f (n,xs)).bind (continueRight op f n p) = (g (n,xs)).bind (continueRight op g n p)
    rw [h xs hx]
    have hm := h p.2.2 (tokenSuffix_trans (readPair_suffix n xs p hp) hx)
    have hc : continueRight op f n p = continueRight op g n p := by
      funext r
      cases r <;> simp only [continueRight,Sum.elim,hm]
    rw [hc]

theorem step_ext (f g : Recursor) (n : ℕ) (root xs : TermTokens)
    (hx : TokenSuffix xs root)
    (hsame : ∀ s, TokenSuffix s root → f (n,s) = g (n,s))
    (hnext : ∀ s, TokenSuffix s root → f (n+1,s) = g (n+1,s)) :
    step n f xs = step n g xs := by
  cases xs with
  | nil => rfl
  | cons tag tail =>
    have ht := tokenSuffix_trans (tokenSuffix_tail tag tail) hx
    have hb (op : Yasuhara.Iteration.Binary) := binaryScan_ext op f g n root tail ht hsame
    change headStep n f (tag,tail) = headStep n g (tag,tail)
    cases tag <;> simp [headStep,hsame tail ht,hnext tail ht,hb]

theorem table_correct (fuel bound : ℕ) (root : TermTokens) (n : ℕ) (xs : TermTokens)
    (hn : n + fuel ≤ bound) (hx : TokenSuffix xs root) :
    tableLookup (table fuel bound root) (n,xs) = approx fuel n xs := by
  induction fuel generalizing n xs with
  | zero => rfl
  | succ fuel ih =>
    change tableLookup (tableUpdate (bound,root) (table fuel bound root)) (n,xs) = _
    have hmem : n ∈ List.range (bound+1) := List.mem_range.mpr (by omega)
    simp only [tableLookup,tableUpdate]
    rw [scopeLookup_map _ _ n hmem, rowLookup_map _ _ xs (tokenSuffixes_complete hx)]
    change step n (tableLookup (table fuel bound root)) xs = step n (fun k => approx fuel k.1 k.2) xs
    exact step_ext _ _ n root xs hx
      (fun s hs => ih n s (by omega) hs)
      (fun s hs => ih (n+1) s (by omega) hs)

/-- The scope budget reserves room for every binder crossed during descent. -/
def uniform (p : ℕ × ℕ × TermTokens) : Output :=
  tableLookup (table p.1 (p.2.1+p.1) p.2.2) p.2

theorem uniform_primrec : Primrec uniform := by
  have hp : Primrec (fun p : ℕ × ℕ × TermTokens => (p.2.1+p.1,p.2.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).pair (Primrec.snd.comp Primrec.snd)
  exact tableLookup_primrec.comp (table_primrec.comp hp Primrec.fst) Primrec.snd

theorem uniform_correct (p : ℕ × ℕ × TermTokens) :
    uniform p = approx p.1 p.2.1 p.2.2 :=
  table_correct p.1 (p.2.1+p.1) p.2.2 p.2.1 p.2.2 (Nat.le_refl _) (tokenSuffix_refl _)

theorem approx_primrec : Primrec (fun p : ℕ × ℕ × TermTokens => approx p.1 p.2.1 p.2.2) :=
  uniform_primrec.of_eq uniform_correct

theorem approx_computable : Computable (fun p : ℕ × ℕ × TermTokens => approx p.1 p.2.1 p.2.2) :=
  approx_primrec.to_comp

theorem leaf_encode {n : ℕ} (q : QF n) (rest : TermTokens) :
    leaf n (CoreTranslation.encodeCore (qfToCore q) ++ rest) =
      some (.inl (YasuharaUniformBranches.qfCode q)) := by
  unfold leaf
  rw [parseCoreFromInput_encode]
  change (YasuharaUniformBranches.validateQF n (CoreTranslation.encodeCore (qfToCore q))).map Sum.inl = _
  rw [YasuharaUniformBranches.validateQF_restore, YasuharaUniformNormalization.scopeQFDecode_encode]
  rfl

theorem continueRight_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (typed : YasuharaBoundedTraversal.Recursor n) (p q : Formula n) (rest : TermTokens)
    (r : YasuharaIterationBranches.ScanResult n)
    (hq : rec (n,CoreTranslation.encodeCore q ++ rest) = (typed q).map YasuharaUniformBranches.resultCode) :
    continueRight op rec n
      (CoreTranslation.encodeCore p,CoreTranslation.encodeCore q,CoreTranslation.encodeCore q ++ rest)
      (YasuharaUniformBranches.resultCode r) =
    (YasuharaBoundedTraversal.continueRight n op typed (p,q) r).map YasuharaUniformBranches.resultCode := by
  cases r with
  | inl a =>
    change (rec (n,CoreTranslation.encodeCore q ++ rest)).map
      (YasuharaUniformBranches.rightData op (CoreTranslation.encodeCore p) (YasuharaUniformBranches.qfCode a)) =
      ((typed q).map (YasuharaIterationBranches.rightData n op p a)).map YasuharaUniformBranches.resultCode
    rw [hq]
    cases typed q with
    | none => rfl
    | some b => cases b <;> cases op <;> rfl
  | inr g => cases op <;> rfl

theorem binaryScan_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (typed : YasuharaBoundedTraversal.Recursor n) (p q : Formula n) (rest : TermTokens)
    (hp : rec (n,CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) =
      (typed p).map YasuharaUniformBranches.resultCode)
    (hq : rec (n,CoreTranslation.encodeCore q ++ rest) = (typed q).map YasuharaUniformBranches.resultCode) :
    binaryScan op rec n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) =
      (YasuharaBoundedTraversal.binaryScan n op typed (p,q)).map YasuharaUniformBranches.resultCode := by
  unfold binaryScan YasuharaBoundedTraversal.binaryScan
  rw [readPair_encode]
  change (rec (n,CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind _ = _
  rw [hp]
  cases ht : typed p with
  | none => rfl
  | some r =>
    change continueRight op rec n
      (CoreTranslation.encodeCore p,CoreTranslation.encodeCore q,CoreTranslation.encodeCore q ++ rest)
      (YasuharaUniformBranches.resultCode r) = _
    exact continueRight_exact op rec typed p q rest r hq

theorem step_binary {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (p q : Formula n) (rest : TermTokens) :
    step n rec (CoreTranslation.encodeCore (op.formula p q) ++ rest) =
      binaryScan op rec n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) := by
  cases op <;> simp [Yasuhara.Iteration.Binary.formula,CoreTranslation.encodeCore,step,headStep,List.append_assoc]

/-- Exact agreement at every fuel; trailing tokens need not themselves be valid. -/
theorem approx_encode (fuel : ℕ) {n : ℕ} (f : Formula n) (rest : TermTokens) :
    approx fuel n (CoreTranslation.encodeCore f ++ rest) =
      (YasuharaBoundedTraversal.scanFuel fuel n f).map YasuharaUniformBranches.resultCode := by
  induction fuel generalizing n f rest with
  | zero => rfl
  | succ fuel ih =>
    cases f with
    | atom a =>
      cases a with
      | eq s t => exact leaf_encode (.atom (.eq s t)) rest
      | lt s t => exact leaf_encode (.atom (.lt s t)) rest
      | cong k hk s t => exact leaf_encode (.atom (.cong k hk s t)) rest
    | top => exact leaf_encode (n := n) .top rest
    | bot => exact leaf_encode (n := n) .bot rest
    | neg p =>
      change (approx fuel n (CoreTranslation.encodeCore p ++ rest)).map YasuharaUniformBranches.negData =
        ((YasuharaBoundedTraversal.scanFuel fuel n p).map (YasuharaIterationBranches.underNegData n)).map YasuharaUniformBranches.resultCode
      rw [ih]
      cases h : YasuharaBoundedTraversal.scanFuel fuel n p with
      | none => rfl
      | some r =>
        change some (YasuharaUniformBranches.negData (YasuharaUniformBranches.resultCode r)) =
          some (YasuharaUniformBranches.resultCode (YasuharaIterationBranches.underNegData n r))
        exact congrArg some (YasuharaUniformBranches.negData_exact r)
    | conj p q =>
      change step n (fun k => approx fuel k.1 k.2) (CoreTranslation.encodeCore (Formula.conj p q) ++ rest) = _
      exact (step_binary .conj (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .conj (fun key : Key => approx fuel key.1 key.2)
          (YasuharaBoundedTraversal.scanFuel fuel n) p q rest (ih p _) (ih q rest))
    | disj p q =>
      change step n (fun k => approx fuel k.1 k.2) (CoreTranslation.encodeCore (Formula.disj p q) ++ rest) = _
      exact (step_binary .disj (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .disj (fun key : Key => approx fuel key.1 key.2)
          (YasuharaBoundedTraversal.scanFuel fuel n) p q rest (ih p _) (ih q rest))
    | imp p q =>
      change step n (fun k => approx fuel k.1 k.2) (CoreTranslation.encodeCore (Formula.imp p q) ++ rest) = _
      exact (step_binary .imp (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .imp (fun key : Key => approx fuel key.1 key.2)
          (YasuharaBoundedTraversal.scanFuel fuel n) p q rest (ih p _) (ih q rest))
    | iff p q =>
      change step n (fun k => approx fuel k.1 k.2) (CoreTranslation.encodeCore (Formula.iff p q) ++ rest) = _
      exact (step_binary .iff (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .iff (fun key : Key => approx fuel key.1 key.2)
          (YasuharaBoundedTraversal.scanFuel fuel n) p q rest (ih p _) (ih q rest))
    | ex p =>
      change (approx fuel (n+1) (CoreTranslation.encodeCore p ++ rest)).bind (YasuharaUniformBranches.exData n) =
        ((YasuharaBoundedTraversal.scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underExData n)).map YasuharaUniformBranches.resultCode
      rw [ih]
      cases h : YasuharaBoundedTraversal.scanFuel fuel (n+1) p with
      | none => rfl
      | some r =>
        change YasuharaUniformBranches.exData n (YasuharaUniformBranches.resultCode r) =
          some (YasuharaUniformBranches.resultCode (YasuharaIterationBranches.underExData n r))
        exact YasuharaUniformBranches.exData_exact r
    | all p =>
      change (approx fuel (n+1) (CoreTranslation.encodeCore p ++ rest)).bind (YasuharaUniformBranches.allData n) =
        ((YasuharaBoundedTraversal.scanFuel fuel (n+1) p).map (YasuharaIterationBranches.underAllData n)).map YasuharaUniformBranches.resultCode
      rw [ih]
      cases h : YasuharaBoundedTraversal.scanFuel fuel (n+1) p with
      | none => rfl
      | some r =>
        change YasuharaUniformBranches.allData n (YasuharaUniformBranches.resultCode r) =
          some (YasuharaUniformBranches.resultCode (YasuharaIterationBranches.underAllData n r))
        exact YasuharaUniformBranches.allData_exact r

/-- Full validation is performed even when the recursion could skip a subtree. -/
def run (fuel n : ℕ) (xs : TermTokens) : Output :=
  (YasuharaUniformBranches.validateFormula n xs).bind (fun _ => approx fuel n xs)

theorem run_primrec : Primrec (fun p : ℕ × ℕ × TermTokens => run p.1 p.2.1 p.2.2) :=
  Primrec.option_bind
    (YasuharaUniformBranches.validateFormula_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (approx_primrec.comp Primrec.fst)

theorem run_encode (fuel : ℕ) {n : ℕ} (f : Formula n) :
    run fuel n (CoreTranslation.encodeCore f) =
      (YasuharaBoundedTraversal.scanFuel fuel n f).map YasuharaUniformBranches.resultCode := by
  unfold run
  rw [YasuharaUniformBranches.validateFormula_restore,CoreTranslation.decodeCore_encode]
  change approx fuel n (CoreTranslation.encodeCore f) = _
  simpa only [List.append_nil] using approx_encode fuel f []

theorem run_spec (fuel n : ℕ) (xs : TermTokens) :
    run fuel n xs = (CoreTranslation.decodeCore n xs).bind
      (fun f => (YasuharaBoundedTraversal.scanFuel fuel n f).map YasuharaUniformBranches.resultCode) := by
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [run,YasuharaUniformBranches.validateFormula_restore,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n xs f hd
    subst xs
    simpa only [Option.bind_some] using run_encode fuel f

/-- Canonical outer packing is checked before full-stream validation. -/
def scanNumber (fuel n code : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.canonicalTokens code).bind
    (fun xs => (run fuel n xs).map Encodable.encode)

theorem scanNumber_primrec : Primrec (fun p : ℕ × ℕ × ℕ => scanNumber p.1 p.2.1 p.2.2) := by
  have hb : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (xs : TermTokens) =>
      (run p.1 p.2.1 xs).map Encodable.encode) :=
    (Primrec.option_map₁ Primrec.encode).comp (run_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
  exact Primrec.option_bind
    (YasuharaUniformNormalization.canonicalTokens_primrec.comp (Primrec.snd.comp Primrec.snd)) hb

theorem scanNumber_computable : Computable (fun p : ℕ × ℕ × ℕ => scanNumber p.1 p.2.1 p.2.2) :=
  scanNumber_primrec.to_comp

theorem scanNumber_encode (fuel : ℕ) {n : ℕ} (f : Formula n) :
    scanNumber fuel n (Encodable.encode f) =
      (YasuharaBoundedTraversal.scanFuel fuel n f).map Encodable.encode := by
  rw [CoreTranslation.core_encode_eq]
  unfold scanNumber
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  change (run fuel n (CoreTranslation.encodeCore f)).map Encodable.encode = _
  rw [run_encode]
  cases YasuharaBoundedTraversal.scanFuel fuel n f with
  | none => rfl
  | some r => exact congrArg some (YasuharaUniformBranches.resultCode_encode r)

theorem scanNumber_legacy_on_encode (fuel : ℕ) {n : ℕ} (f : Formula n) :
    scanNumber fuel n (Encodable.encode f) = YasuharaBoundedTraversal.scanNumber fuel n (Encodable.encode f) := by
  rw [scanNumber_encode,YasuharaBoundedTraversal.scanNumber_encode]

/-- A single traversal with an input-derived sufficient fuel bound. -/
def advanceTokens (n : ℕ) (xs : TermTokens) : Output := run xs.length n xs

theorem advanceTokens_primrec : Primrec₂ advanceTokens :=
  run_primrec.comp ((Primrec.list_length.comp Primrec.snd).pair (Primrec.fst.pair Primrec.snd))

def advanceNumber (n code : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.canonicalTokens code).bind
    (fun xs => (advanceTokens n xs).map Encodable.encode)

theorem advanceNumber_primrec : Primrec₂ advanceNumber :=
  Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)
    ((Primrec.option_map₁ Primrec.encode).comp
      (advanceTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem advanceNumber_computable : Computable₂ advanceNumber := advanceNumber_primrec.to_comp

theorem advanceTokens_encode {n : ℕ} (f : Formula n) :
    advanceTokens n (CoreTranslation.encodeCore f) =
      some (YasuharaUniformBranches.resultCode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) := by
  unfold advanceTokens
  rw [run_encode,YasuharaBoundedTraversal.scanFuel_token_length]
  rfl

theorem advanceNumber_encode {n : ℕ} (f : Formula n) :
    advanceNumber n (Encodable.encode f) = some (Encodable.encode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) := by
  rw [CoreTranslation.core_encode_eq]
  unfold advanceNumber
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  change (advanceTokens n (CoreTranslation.encodeCore f)).map Encodable.encode = _
  rw [advanceTokens_encode]
  exact congrArg some (YasuharaUniformBranches.resultCode_encode _)

theorem scanNumber_decode (fuel : ℕ) {n : ℕ} (f : Formula n) :
    (scanNumber fuel n (Encodable.encode f)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      YasuharaBoundedTraversal.scanFuel fuel n f := by
  rw [scanNumber_encode]
  cases YasuharaBoundedTraversal.scanFuel fuel n f with
  | none => rfl
  | some r => exact Encodable.encodek r

theorem run_sound (fuel n : ℕ) (xs : TermTokens) (out : Result)
    (h : run fuel n xs = some out) :
    ∃ f : Formula n, ∃ r : YasuharaIterationBranches.ScanResult n,
      CoreTranslation.encodeCore f = xs ∧
      YasuharaBoundedTraversal.scanFuel fuel n f = some r ∧ YasuharaUniformBranches.resultCode r = out := by
  rw [run_spec] at h
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [hd] at h
  | some f =>
    cases hr : YasuharaBoundedTraversal.scanFuel fuel n f with
    | none => simp [hd,hr] at h
    | some r =>
      refine ⟨f,r,CoreTranslation.decodeCore_sound n xs f hd,hr,?_⟩
      simpa [hd,hr] using h

theorem scanNumber_sound (fuel n code out : ℕ) (h : scanNumber fuel n code = some out) :
    ∃ f : Formula n, ∃ r : YasuharaIterationBranches.ScanResult n,
      Encodable.encode f = code ∧ YasuharaBoundedTraversal.scanFuel fuel n f = some r ∧
      Encodable.encode r = out := by
  unfold scanNumber at h
  cases hx : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [hx] at h
  | some xs =>
    cases hr : run fuel n xs with
    | none => simp [hx,hr] at h
    | some raw =>
      obtain ⟨f,r,hf,hs,he⟩ := run_sound fuel n xs raw hr
      refine ⟨f,r,?_,hs,?_⟩
      · rw [CoreTranslation.core_encode_eq,hf]
        exact YasuharaUniformNormalization.canonicalTokens_sound code xs hx
      · have ho : Encodable.encode raw = out := by simpa [hx,hr] using h
        rw [← he,YasuharaUniformBranches.resultCode_encode] at ho
        exact ho

theorem scanNumber_reject (fuel n code : ℕ)
    (h : Encodable.decode (α := Formula n) code = none) : scanNumber fuel n code = none := by
  cases hs : scanNumber fuel n code with
  | none => rfl
  | some out =>
    obtain ⟨f,r,hf,_,_⟩ := scanNumber_sound fuel n code out hs
    rw [← hf,Encodable.encodek] at h
    cases h

theorem scanNumber_progress (fuel n code out : ℕ) (h : scanNumber fuel n code = some out) :
    ∃ f : Formula n, ∃ r : YasuharaIterationBranches.ScanResult n,
      Encodable.encode f = code ∧ Encodable.decode out = some r ∧
      r = YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f) ∧
      YasuharaIterationBranches.Valid f r := by
  obtain ⟨f,r,hf,hr,ho⟩ := scanNumber_sound fuel n code out h
  refine ⟨f,r,hf,?_,YasuharaBoundedTraversal.scanFuel_sound fuel n f r hr,
    YasuharaBoundedTraversal.scanFuel_valid fuel n f r hr⟩
  rw [← ho]
  exact Encodable.encodek r

theorem advanceNumber_decode {n : ℕ} (f : Formula n) :
    (advanceNumber n (Encodable.encode f)).bind (Encodable.decode (α := YasuharaIterationBranches.ScanResult n)) =
      some (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) := by
  rw [advanceNumber_encode]
  exact Encodable.encodek _

theorem advanceTokens_spec (n : ℕ) (xs : TermTokens) :
    advanceTokens n xs = (CoreTranslation.decodeCore n xs).map
      (fun f => YasuharaUniformBranches.resultCode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) := by
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [advanceTokens,run_spec,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n xs f hd
    subst xs
    simpa only [Option.map_some] using advanceTokens_encode f

theorem advanceNumber_sound (n code out : ℕ) (h : advanceNumber n code = some out) :
    ∃ f : Formula n, Encodable.encode f = code ∧
      out = Encodable.encode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f)) := by
  unfold advanceNumber at h
  cases hx : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [hx] at h
  | some xs =>
    simp only [hx,Option.bind_some] at h
    change (advanceTokens n xs).map Encodable.encode = some out at h
    rw [advanceTokens_spec] at h
    cases hd : CoreTranslation.decodeCore n xs with
    | none => simp [hd] at h
    | some f =>
      have hf : Encodable.encode f = code := by
        rw [CoreTranslation.core_encode_eq,CoreTranslation.decodeCore_sound n xs f hd]
        exact YasuharaUniformNormalization.canonicalTokens_sound code xs hx
      refine ⟨f,hf,?_⟩
      simpa [hd,YasuharaUniformBranches.resultCode_encode] using h.symm

theorem advanceNumber_reject (n code : ℕ)
    (h : Encodable.decode (α := Formula n) code = none) : advanceNumber n code = none := by
  cases hs : advanceNumber n code with
  | none => rfl
  | some out =>
    obtain ⟨f,hf,_⟩ := advanceNumber_sound n code out hs
    rw [← hf,Encodable.encodek] at h
    cases h

theorem advanceNumber_progress (n code out : ℕ) (h : advanceNumber n code = some out) :
    ∃ f : Formula n, ∃ r : YasuharaIterationBranches.ScanResult n,
      Encodable.encode f = code ∧ Encodable.decode out = some r ∧ YasuharaIterationBranches.Valid f r := by
  obtain ⟨f,hf,ho⟩ := advanceNumber_sound n code out h
  refine ⟨f,YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f),hf,?_,
    YasuharaIterationBranches.erase_valid _⟩
  rw [ho]
  exact Encodable.encodek _

theorem scanNumber_zero {n : ℕ} (f : Formula n) : scanNumber 0 n (Encodable.encode f) = none := by
  rw [scanNumber_encode]
  rfl

theorem scanNumber_top (n : ℕ) : scanNumber 1 n (Encodable.encode (Formula.top : Formula n)) =
    some (Encodable.encode (Sum.inl (QF.top : QF n) : YasuharaIterationBranches.ScanResult n)) := by
  rw [scanNumber_encode]
  rfl

theorem scanNumber_bot (n : ℕ) : scanNumber 1 n (Encodable.encode (Formula.bot : Formula n)) =
    some (Encodable.encode (Sum.inl (QF.bot : QF n) : YasuharaIterationBranches.ScanResult n)) := by
  rw [scanNumber_encode]
  rfl

theorem scanNumber_ex_top_insufficient (n : ℕ) :
    scanNumber 1 n (Encodable.encode (Formula.ex .top : Formula n)) = none := by
  rw [scanNumber_encode]
  rfl

theorem scanNumber_ex_done {n : ℕ} (q : QF (n+1))
    (fuel : ℕ) (h : YasuharaBoundedTraversal.scanFuel fuel (n+1) (qfToCore q) = some (.inl q)) :
    scanNumber (fuel+1) n (Encodable.encode (Formula.ex (qfToCore q))) =
      some (Encodable.encode (YasuharaIterationBranches.underExData n (.inl q))) := by
  rw [scanNumber_encode]
  change ((YasuharaBoundedTraversal.scanFuel fuel (n+1) (qfToCore q)).map
    (YasuharaIterationBranches.underExData n)).map Encodable.encode = _
  rw [h]
  rfl

theorem scanNumber_all_done {n : ℕ} (q : QF (n+1))
    (fuel : ℕ) (h : YasuharaBoundedTraversal.scanFuel fuel (n+1) (qfToCore q) = some (.inl q)) :
    scanNumber (fuel+1) n (Encodable.encode (Formula.all (qfToCore q))) =
      some (Encodable.encode (YasuharaIterationBranches.underAllData n (.inl q))) := by
  rw [scanNumber_encode]
  change ((YasuharaBoundedTraversal.scanFuel fuel (n+1) (qfToCore q)).map
    (YasuharaIterationBranches.underAllData n)).map Encodable.encode = _
  rw [h]
  rfl

theorem scanNumber_left_reduced {n : ℕ} (op : Yasuhara.Iteration.Binary)
    (fuel : ℕ) (p q g : Formula n)
    (h : YasuharaBoundedTraversal.scanFuel fuel n p = some (.inr g)) :
    scanNumber (fuel+1) n (Encodable.encode (op.formula p q)) =
      some (Encodable.encode (Sum.inr (op.formula g q) : YasuharaIterationBranches.ScanResult n)) := by
  rw [scanNumber_encode]
  have he := YasuharaBoundedTraversal.binaryScan_left op (YasuharaBoundedTraversal.scanFuel fuel n) p q g h
  cases op <;> change (YasuharaBoundedTraversal.binaryScan n _ (YasuharaBoundedTraversal.scanFuel fuel n) (p,q)).map Encodable.encode = _
  all_goals exact congrArg (fun z : Option (YasuharaIterationBranches.ScanResult n) => z.map Encodable.encode) he

theorem advanceNumber_scope_zero (f : Formula 0) :
    advanceNumber 0 (Encodable.encode f) = some (Encodable.encode (YasuharaIterationBranches.erase (Yasuhara.Iteration.advance f))) :=
  advanceNumber_encode f

end YuTong.Presburger.ComputabilityFoundation.YasuharaUniformTraversal
