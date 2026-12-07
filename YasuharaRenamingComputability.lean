module

public import YasuharaEnvironmentComputability

/-!
Uniform renaming primitives for the existing historical prenex preprocessing.
Finite maps are lists in source-index order. Validation checks every image,
including unused variables. Term/atom encodings and original transformations
are unchanged. QF and Prenex recursive traversal remain separate checkpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaRenaming

abbrev MapCode := List ℕ
abbrev Bounds := ℕ × ℕ
abbrev Request := Bounds × MapCode × ℕ
abbrev Acc := ℕ × TermTokens

/-- The full finite map, not merely its restriction to occurring variables. -/
def Represents {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) : Prop :=
  xs.length = n ∧ ∀ i : Fin n,YasuharaEnvironment.lookup xs i.val = (f i).val

def mapCode {n m : ℕ} (f : Fin n → Fin m) : MapCode :=
  YasuharaEnvironment.valuesOf (fun i => (f i).val)

theorem mapCode_represents {n m : ℕ} (f : Fin n → Fin m) : Represents (mapCode f) f := by
  refine ⟨YasuharaEnvironment.valuesOf_length _,?_⟩
  intro i
  exact congrFun (YasuharaEnvironment.assignment_valuesOf (fun j => (f j).val)) i

def checkIndices (p : ℕ × MapCode) (indices : List ℕ) : Bool :=
  indices.foldr (fun i b => YasuharaTruth.ltBool (YasuharaEnvironment.lookup p.2 i) p.1 && b) true

theorem checkIndices_primrec : Primrec₂ checkIndices := by
  have hs : Primrec₂ (fun (a : (ℕ × MapCode) × List ℕ) (p : ℕ × Bool) =>
      YasuharaTruth.ltBool (YasuharaEnvironment.lookup a.1.2 p.1) a.1.1 && p.2) :=
    boolAnd_primrec.comp
      (YasuharaTruth.ltBool_primrec.comp
        (YasuharaEnvironment.lookup_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const true) hs

theorem checkIndices_correct (m : ℕ) (xs indices : List ℕ) :
    checkIndices (m,xs) indices = true ↔ ∀ i ∈ indices,YasuharaEnvironment.lookup xs i < m := by
  induction indices with
  | nil => simp [checkIndices]
  | cons i indices ih =>
    change (YasuharaTruth.ltBool (YasuharaEnvironment.lookup xs i) m && checkIndices (m,xs) indices) = true ↔ _
    simp [YasuharaTruth.ltBool,ih]

def validMap (b : Bounds) (xs : MapCode) : Bool :=
  YasuharaTruth.eqBool xs.length b.1 && checkIndices (b.2,xs) (List.range b.1)

theorem validMap_primrec : Primrec₂ validMap :=
  boolAnd_primrec.comp
    (YasuharaTruth.eqBool_primrec.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    (checkIndices_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)))

theorem validMap_correct (n m : ℕ) (xs : MapCode) :
    validMap (n,m) xs = true ↔ xs.length = n ∧ ∀ i : Fin n,YasuharaEnvironment.lookup xs i.val < m := by
  have h : validMap (n,m) xs = true ↔
      xs.length = n ∧ ∀ i : ℕ,i < n → YasuharaEnvironment.lookup xs i < m := by
    simp [validMap,YasuharaTruth.eqBool,checkIndices_correct]
  rw [h]
  constructor
  · rintro ⟨hl,hv⟩
    exact ⟨hl,fun i => hv i.val i.isLt⟩
  · rintro ⟨hl,hv⟩
    exact ⟨hl,fun i hi => hv ⟨i,hi⟩⟩

theorem validMap_represents {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) :
    validMap (n,m) xs = true := by
  apply (validMap_correct n m xs).mpr
  refine ⟨h.1,?_⟩
  intro i
  rw [h.2 i]
  exact (f i).isLt

theorem validMap_exists (n m : ℕ) (xs : MapCode) :
    validMap (n,m) xs = true ↔ ∃ f : Fin n → Fin m,Represents xs f := by
  constructor
  · intro h
    obtain ⟨hl,hv⟩ := (validMap_correct n m xs).mp h
    exact ⟨fun i => ⟨YasuharaEnvironment.lookup xs i.val,hv i⟩,hl,fun _ => rfl⟩
  · rintro ⟨f,hf⟩
    exact validMap_represents xs f hf

theorem validMap_mapCode {n m : ℕ} (f : Fin n → Fin m) : validMap (n,m) (mapCode f) = true :=
  validMap_represents _ f (mapCode_represents f)

theorem lookup_map_of_lt (xs : List ℕ) (g : ℕ → ℕ) (i : ℕ) (hi : i < xs.length) :
    YasuharaEnvironment.lookup (xs.map g) i = g (YasuharaEnvironment.lookup xs i) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have ht : i < xs.length := by simpa using hi
      simpa only [List.map_cons,YasuharaEnvironment.lookup_cons_succ] using ih i ht

/-- New binder stays at zero; every old image moves above it. -/
def liftCode (xs : MapCode) : MapCode := 0 :: xs.map Nat.succ

theorem liftCode_primrec : Primrec liftCode := by
  have hs : Primrec₂ (fun (_ : MapCode) (i : ℕ) => i+1) := Primrec.succ.comp Primrec.snd
  exact Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_map Primrec.id hs)

theorem liftCode_represents {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) :
    Represents (liftCode xs) (Yasuhara.Preprocessing.liftMap f) := by
  refine ⟨by simp [liftCode,h.1],?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change YasuharaEnvironment.lookup (0 :: xs.map Nat.succ) (j.val+1) = (f j).val+1
    rw [YasuharaEnvironment.lookup_cons_succ,lookup_map_of_lt xs Nat.succ j.val (by rw [h.1]; exact j.isLt),h.2 j]

theorem liftCode_valid (n m : ℕ) (xs : MapCode) (h : validMap (n,m) xs = true) :
    validMap (n+1,m+1) (liftCode xs) = true := by
  obtain ⟨f,hf⟩ := (validMap_exists n m xs).mp h
  exact validMap_represents _ _ (liftCode_represents xs f hf)

/-- Right-to-left term-only scanner. Index payloads are rebuilt at variables. -/
def step (xs : MapCode) (p : Encoding.Token × Acc) : Acc :=
  if p.1 = .indexEnd then (0,p.2.2)
  else if p.1 = .indexStep then (p.2.1+1,p.2.2)
  else if p.1 = .var then (0,Encoding.Token.var ::
    (Encoding.encodeIndex (YasuharaEnvironment.lookup xs p.2.1) ++ p.2.2))
  else (0,p.1 :: p.2.2)

theorem step_primrec : Primrec₂ step := by
  have ht : Primrec (fun p : MapCode × (Encoding.Token × Acc) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : MapCode × (Encoding.Token × Acc) => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : MapCode × (Encoding.Token × Acc) => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun p : MapCode × (Encoding.Token × Acc) => Encoding.Token.var ::
      (Encoding.encodeIndex (YasuharaEnvironment.lookup p.1 p.2.2.1) ++ p.2.2.2)) :=
    Primrec.list_cons.comp (Primrec.const Encoding.Token.var)
      (Primrec.list_append.comp (encodeIndex_primrec.comp (YasuharaEnvironment.lookup_primrec.comp Primrec.fst hi)) hr)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexEnd)) ((Primrec.const 0).pair hr)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) ((Primrec.succ.comp hi).pair hr)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var)) ((Primrec.const 0).pair hv)
        ((Primrec.const 0).pair (Primrec.list_cons.comp ht hr))))

def scan (xs : MapCode) (tokens : TermTokens) (a : Acc) : Acc :=
  tokens.foldr (fun tag rest => step xs (tag,rest)) a

theorem scan_primrec : Primrec₂ (fun (p : MapCode × Acc) tokens => scan p.1 tokens p.2) := by
  have hs : Primrec₂ (fun (a : (MapCode × Acc) × TermTokens) (p : Encoding.Token × Acc) => step a.1.1 p) :=
    step_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_foldr Primrec.snd (Primrec.snd.comp Primrec.fst) hs

theorem scan_append (xs : MapCode) (s t : TermTokens) (a : Acc) :
    scan xs (s ++ t) a = scan xs s (scan xs t a) := by
  induction s with
  | nil => rfl
  | cons tag s ih => exact congrArg (fun b => step xs (tag,b)) ih

theorem scan_index (xs : MapCode) (i : ℕ) (a : Acc) :
    scan xs (Encoding.encodeIndex i) a = (i,a.2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step xs (.indexStep,scan xs (Encoding.encodeIndex i) a) = _
    rw [ih]
    rfl

theorem scan_term {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m)
    (h : ∀ i : Fin n,YasuharaEnvironment.lookup xs i.val = (f i).val) (t : Term n) (a : Acc) :
    scan xs (Encoding.encodeTerm t) a = (0,Encoding.encodeTerm (t.rename f) ++ a.2) := by
  induction t generalizing a with
  | zero => rfl
  | var i =>
    change step xs (.var,scan xs (Encoding.encodeIndex i.val) a) = _
    rw [scan_index]
    simp [step,Term.rename,Encoding.encodeTerm,h i]
  | succ t ih =>
    change step xs (.succ,scan xs (Encoding.encodeTerm t) a) = _
    rw [ih]
    rfl
  | add s t hs ht =>
    change step xs (.add,scan xs (Encoding.encodeTerm s ++ Encoding.encodeTerm t) a) = _
    rw [scan_append,ht,hs]
    simp [step,Term.rename,Encoding.encodeTerm,List.append_assoc]

def termTokens (xs : MapCode) (tokens : TermTokens) : TermTokens := (scan xs tokens (0,[])).2

theorem termTokens_primrec : Primrec₂ termTokens :=
  Primrec.snd.comp (scan_primrec.comp (Primrec.fst.pair (Primrec.const ((0,[]) : Acc))) Primrec.snd)

theorem termTokens_exact {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (t : Term n) :
    termTokens xs (Encoding.encodeTerm t) = Encoding.encodeTerm (t.rename f) := by
  unfold termTokens
  rw [scan_term xs f h.2]
  exact List.append_nil _

theorem term_rename_primrec {n m : ℕ} (f : Fin n → Fin m) : Primrec (fun t : Term n => t.rename f) := by
  apply term_primrec_of_encoded
  exact Primrec.of_eq (termTokens_primrec.comp (Primrec.const (mapCode f)) (term_token_encode_primrec n))
    (fun t => termTokens_exact _ f (mapCode_represents f) t)

def pairTokens (xs : MapCode) (p : YasuharaUniformLiterals.PairCode) : YasuharaUniformLiterals.PairCode :=
  (termTokens xs p.1,termTokens xs p.2)

theorem pairTokens_primrec : Primrec₂ pairTokens :=
  (termTokens_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (termTokens_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

def congruenceTokens (xs : MapCode) (p : YasuharaUniformLiterals.CongCode) : YasuharaUniformLiterals.CongCode :=
  (p.1,pairTokens xs p.2)

theorem congruenceTokens_primrec : Primrec₂ congruenceTokens :=
  (Primrec.fst.comp Primrec.snd).pair (pairTokens_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

def positiveTokens (xs : MapCode) : YasuharaUniformLiterals.PositiveCode → YasuharaUniformLiterals.PositiveCode :=
  Sum.elim (fun p => Sum.inl (pairTokens xs p)) (fun p => Sum.inr (congruenceTokens xs p))

theorem positiveTokens_primrec : Primrec₂ positiveTokens :=
  YasuharaStep3Computability.sumDispatch_primrec _ _
    (sumLeft_primrec.comp pairTokens_primrec) (sumRight_primrec.comp congruenceTokens_primrec)

def atomTokens (xs : MapCode) : YasuharaUniformLiterals.AtomCode → YasuharaUniformLiterals.AtomCode :=
  Sum.elim (fun p => Sum.inl (pairTokens xs p)) (fun p => Sum.inr (positiveTokens xs p))

theorem atomTokens_primrec : Primrec₂ atomTokens :=
  YasuharaStep3Computability.sumDispatch_primrec _ _
    (sumLeft_primrec.comp pairTokens_primrec) (sumRight_primrec.comp positiveTokens_primrec)

theorem atomTokens_exact {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (a : Atom n) :
    atomTokens xs (YasuharaUniformLiterals.atomCode a) =
      YasuharaUniformLiterals.atomCode (Yasuhara.Preprocessing.renameAtom f a) := by
  cases a <;> simp [atomTokens,positiveTokens,congruenceTokens,pairTokens,YasuharaUniformLiterals.atomCode,
    Yasuhara.Preprocessing.renameAtom,termTokens_exact xs f h,Sum.elim]

/-- Canonical numeric term input, restored at its source scope. -/
def checkedTerm (n code : ℕ) : Option TermTokens :=
  (YasuharaUniformNormalization.canonicalTokens code).bind (termCanonicalDecodeTokens n)

theorem checkedTerm_primrec : Primrec₂ checkedTerm :=
  Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)
    (termCanonicalDecodeTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem checkedTerm_encode {n : ℕ} (t : Term n) : checkedTerm n (Encodable.encode t) = some (Encoding.encodeTerm t) := by
  change (YasuharaUniformNormalization.canonicalTokens (pack (Encoding.encodeTerm t))).bind (termCanonicalDecodeTokens n) = _
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  change termCanonicalDecodeTokens n (Encoding.encodeTerm t) = _
  rw [termCanonicalDecodeTokens_eq_decode,decodeTerm_encode]
  rfl

theorem checkedTerm_sound (n code : ℕ) (tokens : TermTokens) (h : checkedTerm n code = some tokens) :
    ∃ t : Term n,Encodable.encode t = code ∧ Encoding.encodeTerm t = tokens := by
  cases hc : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [checkedTerm,hc] at h
  | some raw =>
    have hd : (decodeTerm n raw).map Encoding.encodeTerm = some tokens := by
      simpa only [checkedTerm,hc,Option.bind_some,termCanonicalDecodeTokens_eq_decode] using h
    cases ht : decodeTerm n raw with
    | none => simp [ht] at hd
    | some t =>
      have he : Encoding.encodeTerm t = raw := decodeTerm_sound n raw t ht
      refine ⟨t,?_,?_⟩
      · change pack (Encoding.encodeTerm t) = code
        rw [he]
        exact YasuharaUniformNormalization.canonicalTokens_sound code raw hc
      · rw [ht] at hd
        change some (Encoding.encodeTerm t) = some tokens at hd
        exact Option.some.inj hd

/-- Atom codes use their existing field encoding, distinct from formula tokens. -/
def checkedAtom (n code : ℕ) : Option YasuharaUniformLiterals.AtomCode :=
  (YasuharaUniformLiterals.canonicalAtom code).bind (YasuharaUniformLiterals.validateAtom n)

theorem checkedAtom_primrec : Primrec₂ checkedAtom :=
  Primrec.option_bind (YasuharaUniformLiterals.canonicalAtom_primrec.comp Primrec.snd)
    (YasuharaUniformLiterals.validateAtom_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem checkedAtom_encode {n : ℕ} (a : Atom n) :
    checkedAtom n (Encodable.encode a) = some (YasuharaUniformLiterals.atomCode a) := by
  unfold checkedAtom
  rw [YasuharaUniformLiterals.canonicalAtom_encode]
  exact YasuharaUniformLiterals.validateAtom_encode a

theorem checkedAtom_sound (n code : ℕ) (r : YasuharaUniformLiterals.AtomCode) (h : checkedAtom n code = some r) :
    ∃ a : Atom n,Encodable.encode a = code ∧ YasuharaUniformLiterals.atomCode a = r := by
  cases hc : YasuharaUniformLiterals.canonicalAtom code with
  | none => simp [checkedAtom,hc] at h
  | some raw =>
    have hd : (YasuharaUniformLiterals.restoreAtom n raw).map YasuharaUniformLiterals.atomCode = some r := by
      simpa only [checkedAtom,hc,Option.bind_some,YasuharaUniformLiterals.validateAtom_restore] using h
    cases ha : YasuharaUniformLiterals.restoreAtom n raw with
    | none => simp [ha] at hd
    | some a =>
      have he := YasuharaUniformLiterals.restoreAtom_sound n raw a ha
      refine ⟨a,?_,?_⟩
      · rw [← YasuharaUniformLiterals.atomCode_encode a,he]
        exact YasuharaUniformLiterals.canonicalAtom_sound code raw hc
      · rw [ha] at hd
        change some (YasuharaUniformLiterals.atomCode a) = some r at hd
        exact Option.some.inj hd

def termNumber (p : Request) : Option ℕ :=
  if validMap p.1 p.2.1 = true then
    (checkedTerm p.1.1 p.2.2).map (fun tokens => pack (termTokens p.2.1 tokens))
  else none

def atomNumber (p : Request) : Option ℕ :=
  if validMap p.1 p.2.1 = true then
    (checkedAtom p.1.1 p.2.2).map (fun r => Encodable.encode (atomTokens p.2.1 r))
  else none

theorem termNumber_primrec : Primrec termNumber := by
  have hv : Primrec (fun p : Request => validMap p.1 p.2.1) := validMap_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : Request) tokens => pack (termTokens p.2.1 tokens)) :=
    pack_primrec.comp (termTokens_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true))
    (Primrec.option_map (checkedTerm_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hs)
    (Primrec.const none)

theorem atomNumber_primrec : Primrec atomNumber := by
  have hv : Primrec (fun p : Request => validMap p.1 p.2.1) := validMap_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hs : Primrec₂ (fun (p : Request) r => Encodable.encode (atomTokens p.2.1 r)) :=
    Primrec.encode.comp (atomTokens_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true))
    (Primrec.option_map (checkedAtom_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hs)
    (Primrec.const none)

theorem termNumber_encode {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (t : Term n) :
    termNumber ((n,m),xs,Encodable.encode t) = some (Encodable.encode (t.rename f)) := by
  have hv := validMap_represents xs f h
  unfold termNumber
  simp only [hv,ite_true,checkedTerm_encode]
  change some (pack (termTokens xs (Encoding.encodeTerm t))) = some (pack (Encoding.encodeTerm (t.rename f)))
  rw [termTokens_exact xs f h]

theorem atomNumber_encode {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (a : Atom n) :
    atomNumber ((n,m),xs,Encodable.encode a) = some (Encodable.encode (Yasuhara.Preprocessing.renameAtom f a)) := by
  have hv := validMap_represents xs f h
  unfold atomNumber
  simp only [hv,ite_true,checkedAtom_encode]
  change some (Encodable.encode (atomTokens xs (YasuharaUniformLiterals.atomCode a))) = _
  rw [atomTokens_exact xs f h,YasuharaUniformLiterals.atomCode_encode]

theorem termNumber_sound (p : Request) (out : ℕ) (h : termNumber p = some out) :
    ∃ f : Fin p.1.1 → Fin p.1.2,Represents p.2.1 f ∧ ∃ t : Term p.1.1,
      Encodable.encode t = p.2.2 ∧ out = Encodable.encode (t.rename f) := by
  by_cases hv : validMap p.1 p.2.1 = true
  · obtain ⟨f,hf⟩ := (validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    cases hd : checkedTerm p.1.1 p.2.2 with
    | none => simp [termNumber,hv,hd] at h
    | some tokens =>
      obtain ⟨t,ht,_⟩ := checkedTerm_sound _ _ _ hd
      refine ⟨f,hf,t,ht,?_⟩
      have he := termNumber_encode p.2.1 f hf t
      rw [ht] at he
      exact (Option.some.inj (he.symm.trans h)).symm
  · simp [termNumber,hv] at h

theorem atomNumber_sound (p : Request) (out : ℕ) (h : atomNumber p = some out) :
    ∃ f : Fin p.1.1 → Fin p.1.2,Represents p.2.1 f ∧ ∃ a : Atom p.1.1,
      Encodable.encode a = p.2.2 ∧ out = Encodable.encode (Yasuhara.Preprocessing.renameAtom f a) := by
  by_cases hv : validMap p.1 p.2.1 = true
  · obtain ⟨f,hf⟩ := (validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    cases hd : checkedAtom p.1.1 p.2.2 with
    | none => simp [atomNumber,hv,hd] at h
    | some r =>
      obtain ⟨a,ha,_⟩ := checkedAtom_sound _ _ _ hd
      refine ⟨f,hf,a,ha,?_⟩
      have he := atomNumber_encode p.2.1 f hf a
      rw [ha] at he
      exact (Option.some.inj (he.symm.trans h)).symm
  · simp [atomNumber,hv] at h

theorem termNumber_decode {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (t : Term n) :
    (termNumber ((n,m),xs,Encodable.encode t)).bind (Encodable.decode (α := Term m)) = some (t.rename f) := by
  rw [termNumber_encode xs f h t]
  exact Encodable.encodek _

theorem atomNumber_decode {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f) (a : Atom n) :
    (atomNumber ((n,m),xs,Encodable.encode a)).bind (Encodable.decode (α := Atom m)) =
      some (Yasuhara.Preprocessing.renameAtom f a) := by
  rw [atomNumber_encode xs f h a]
  exact Encodable.encodek _

theorem renameAtom_primrec {n m : ℕ} (f : Fin n → Fin m) : Primrec (Yasuhara.Preprocessing.renameAtom f) := by
  have hr : Primrec (fun a : Atom n => atomNumber ((n,m),mapCode f,Encodable.encode a)) :=
    atomNumber_primrec.comp ((Primrec.const (n,m)).pair ((Primrec.const (mapCode f)).pair Primrec.encode))
  have hd : Primrec (fun a : Atom n => (atomNumber ((n,m),mapCode f,Encodable.encode a)).bind
      (Encodable.decode (α := Atom m))) :=
    (Primrec.option_bind₁ (Primrec.decode : Primrec (Encodable.decode (α := Atom m)))).comp hr
  apply Primrec.option_some_iff.mp
  exact Primrec.of_eq hd (fun a => atomNumber_decode _ f (mapCode_represents f) a)

theorem termNumber_accepts_iff (p : Request) :
    (∃ out,termNumber p = some out) ↔
      validMap p.1 p.2.1 = true ∧ ∃ t : Term p.1.1,Encodable.encode t = p.2.2 := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨f,hf,t,ht,_⟩ := termNumber_sound p out h
    exact ⟨validMap_represents _ _ hf,t,ht⟩
  · rintro ⟨hv,t,ht⟩
    obtain ⟨f,hf⟩ := (validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    refine ⟨Encodable.encode (t.rename f),?_⟩
    have he := termNumber_encode p.2.1 f hf t
    simpa only [ht] using he

theorem atomNumber_accepts_iff (p : Request) :
    (∃ out,atomNumber p = some out) ↔
      validMap p.1 p.2.1 = true ∧ ∃ a : Atom p.1.1,Encodable.encode a = p.2.2 := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨f,hf,a,ha,_⟩ := atomNumber_sound p out h
    exact ⟨validMap_represents _ _ hf,a,ha⟩
  · rintro ⟨hv,a,ha⟩
    obtain ⟨f,hf⟩ := (validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    refine ⟨Encodable.encode (Yasuhara.Preprocessing.renameAtom f a),?_⟩
    have he := atomNumber_encode p.2.1 f hf a
    simpa only [ha] using he

theorem invalid_map_rejected (p : Request) (h : validMap p.1 p.2.1 ≠ true) :
    termNumber p = none ∧ atomNumber p = none := by simp [termNumber,atomNumber,h]

theorem termNumber_semantics (p : Request) (out : ℕ) (h : termNumber p = some out) (ρ : Env p.1.2) :
    ∃ f : Fin p.1.1 → Fin p.1.2,Represents p.2.1 f ∧ ∃ t : Term p.1.1,Encodable.encode t = p.2.2 ∧
      Encodable.decode (α := Term p.1.2) out = some (t.rename f) ∧
      (t.rename f).eval ρ = t.eval (fun i => ρ (f i)) := by
  obtain ⟨f,hf,t,ht,ho⟩ := termNumber_sound p out h
  refine ⟨f,hf,t,ht,?_,Term.eval_rename f t ρ⟩
  rw [ho]
  exact Encodable.encodek _

theorem atomNumber_semantics (p : Request) (out : ℕ) (h : atomNumber p = some out) (ρ : Env p.1.2) :
    ∃ f : Fin p.1.1 → Fin p.1.2,Represents p.2.1 f ∧ ∃ a : Atom p.1.1,Encodable.encode a = p.2.2 ∧
      Encodable.decode (α := Atom p.1.2) out = some (Yasuhara.Preprocessing.renameAtom f a) ∧
      ((Yasuhara.Preprocessing.renameAtom f a).eval ρ ↔ a.eval (fun i => ρ (f i))) := by
  obtain ⟨f,hf,a,ha,ho⟩ := atomNumber_sound p out h
  refine ⟨f,hf,a,ha,?_,Yasuhara.Preprocessing.renameAtom_correct f a ρ⟩
  rw [ho]
  exact Encodable.encodek _

/-- Semantic binder compatibility is the original liftMap theorem. -/
theorem lifted_environment {n m : ℕ} (xs : MapCode) (f : Fin n → Fin m) (h : Represents xs f)
    (x : ℕ) (ρ : Env m) :
    Represents (liftCode xs) (Yasuhara.Preprocessing.liftMap f) ∧
      (fun i => push x ρ (Yasuhara.Preprocessing.liftMap f i)) = push x (fun i => ρ (f i)) :=
  ⟨liftCode_represents xs f h,Yasuhara.Preprocessing.push_liftMap f x ρ⟩

theorem empty_map : validMap (0,0) [] = true := rfl

theorem impossible_target : validMap (1,0) [0] = false := rfl

theorem unused_bad_entry : validMap (2,1) [0,1] = false := rfl

theorem map_length_mismatch : validMap (1,2) [0,1] = false := rfl

theorem permutation_map : validMap (2,2) [1,0] = true := rfl

theorem noninjective_map : validMap (2,1) [0,0] = true := rfl

theorem lifted_permutation : liftCode [1,0] = [0,2,1] := rfl

theorem twice_lifted : liftCode (liftCode [1,0]) = [0,1,3,2] := rfl

theorem bound_zero_preserved (xs : MapCode) :
    termTokens (liftCode xs) (Encoding.encodeTerm (Term.var (0 : Fin 1))) = [.var,.indexEnd] := rfl

theorem free_zero_shifted :
    termTokens (liftCode [0]) (Encoding.encodeTerm (Term.var (1 : Fin 2))) = [.var,.indexStep,.indexEnd] := rfl

theorem congruence_modulus_preserved (xs : MapCode) (k : PositiveCoefficient) (s t : TermTokens) :
    atomTokens xs (.inr (.inr (k,s,t))) =
      .inr (.inr (k,termTokens xs s,termTokens xs t)) := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaRenaming
