module

public import YasuharaRenamingComputability

/-!
Exact QF renaming for historical preprocessing. A bounded prefix scanner
consumes a whole atom or one Boolean constructor per step. Modulus payloads
are kept separate from term-variable indices. This is not normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaQFRenaming


abbrev Params := ℕ × YasuharaRenaming.MapCode
abbrev State := TermTokens × TermTokens
abbrev PairRest := YasuharaUniformLiterals.PairCode × TermTokens
abbrev Request := YasuharaRenaming.Request

/-- Two validated terms, with the exact unconsumed suffix. -/
def readTerms (n : ℕ) (code : TermTokens) : Option PairRest :=
  (parseTermFromInput n code).bind (fun p =>
    (parseTermFromInput n p.2).map (fun q => ((p.1,q.1),q.2)))

theorem readTerms_primrec : Primrec₂ readTerms := by
  have hs : Primrec₂ (fun (a : ℕ × TermTokens) (p : TermTokenPair) =>
      (parseTermFromInput a.1 p.2).map (fun q => ((p.1,q.1),q.2))) :=
    Primrec.option_map
      (parseTermFromInput_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd))
  exact Primrec.option_bind parseTermFromInput_primrec hs

theorem readTerms_encode {n : ℕ} (s t : Term n) (rest : TermTokens) :
    readTerms n (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      some ((Encoding.encodeTerm s,Encoding.encodeTerm t),rest) := by
  unfold readTerms
  rw [List.append_assoc,parseTermFromInput_encode]
  change (parseTermFromInput n (Encoding.encodeTerm t ++ rest)).map
    (fun q => ((Encoding.encodeTerm s,q.1),q.2)) = _
  rw [parseTermFromInput_encode]
  rfl

/-- The output fragment includes the untouched atom/modulus prefix. -/
def emitPair (p : Params × TermTokens) (code : TermTokens) : State :=
  Option.casesOn (motive := fun _ => State) (readTerms p.1.1 code) ([],[])
    (fun r => (r.2,p.2 ++ YasuharaRenaming.termTokens p.1.2 r.1.1 ++
      YasuharaRenaming.termTokens p.1.2 r.1.2))

theorem emitPair_primrec : Primrec₂ emitPair := by
  have hm : Primrec (fun p : ((Params × TermTokens) × TermTokens) × PairRest => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec₂ (fun (a : (Params × TermTokens) × TermTokens) (r : PairRest) =>
      (r.2,a.1.2 ++ YasuharaRenaming.termTokens a.1.1.2 r.1.1 ++
        YasuharaRenaming.termTokens a.1.1.2 r.1.2)) :=
    (Primrec.snd.comp Primrec.snd).pair
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (YasuharaRenaming.termTokens_primrec.comp hm (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
        (YasuharaRenaming.termTokens_primrec.comp hm (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  exact Primrec.option_casesOn
    (readTerms_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    (Primrec.const ([],[])) hs

theorem emitPair_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f)
    (pre rest : TermTokens) (s t : Term n) :
    emitPair ((n,xs),pre) (Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      (rest,pre ++ Encoding.encodeTerm (s.rename f) ++ Encoding.encodeTerm (t.rename f)) := by
  unfold emitPair
  rw [readTerms_encode]
  change (rest,pre ++ YasuharaRenaming.termTokens xs (Encoding.encodeTerm s) ++
    YasuharaRenaming.termTokens xs (Encoding.encodeTerm t)) = _
  rw [YasuharaRenaming.termTokens_exact xs f h,YasuharaRenaming.termTokens_exact xs f h]

def congruence (p : Params) (code : TermTokens) : State :=
  Option.casesOn (motive := fun _ => State) (Encoding.readIndex code) ([],[])
    (fun r => emitPair (p,[.indexStep,.var] ++ Encoding.encodeIndex r.1) r.2)

theorem congruence_primrec : Primrec₂ congruence := by
  have hs : Primrec₂ (fun (a : Params × TermTokens) (r : IndexPair) =>
      emitPair (a.1,[.indexStep,.var] ++ Encoding.encodeIndex r.1) r.2) :=
    emitPair_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.list_append.comp (Primrec.const [Encoding.Token.indexStep,.var])
          (encodeIndex_primrec.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_casesOn (readIndex_primrec.comp Primrec.snd) (Primrec.const ([],[])) hs

theorem congruence_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f)
    (k : ℕ) (s t : Term n) (rest : TermTokens) :
    congruence (n,xs) (Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t ++ rest) =
      (rest,[.indexStep,.var] ++ Encoding.encodeIndex k ++
        Encoding.encodeTerm (s.rename f) ++ Encoding.encodeTerm (t.rename f)) := by
  simp only [List.append_assoc]
  unfold congruence
  rw [Encoding.readIndex_encode]
  change emitPair ((n,xs),[.indexStep,.var] ++ Encoding.encodeIndex k)
    (Encoding.encodeTerm s ++ (Encoding.encodeTerm t ++ rest)) = _
  rw [← List.append_assoc,emitPair_encode xs f h]
  simp only [List.append_assoc]

def escapeHead (a : Params) (p : Encoding.Token × TermTokens) : State :=
  if p.1 = .zero then (p.2,[.indexStep,.zero])
  else if p.1 = .succ then (p.2,[.indexStep,.succ])
  else if p.1 = .eq then emitPair (a,[.indexStep,.eq]) p.2
  else if p.1 = .var then congruence a p.2
  else ([],[])

def escape (p : Params) (code : TermTokens) : State :=
  List.casesOn code ([],[]) (fun t tail => escapeHead p (t,tail))

theorem escapeHead_primrec : Primrec₂ escapeHead := by
  have ht : Primrec (fun p : Params × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : Params × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.zero))
    (hr.pair (Primrec.const [Encoding.Token.indexStep,.zero]))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.succ))
      (hr.pair (Primrec.const [Encoding.Token.indexStep,.succ]))
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq))
        (emitPair_primrec.comp (Primrec.fst.pair (Primrec.const [Encoding.Token.indexStep,.eq])) hr)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.var))
          (congruence_primrec.comp Primrec.fst hr) (Primrec.const ([],[])))))

theorem escape_primrec : Primrec₂ escape :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([],[]))
    (escapeHead_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

def head (a : Params) (p : Encoding.Token × TermTokens) : State :=
  if p.1 = .eq then emitPair (a,[.eq]) p.2
  else if p.1 = .indexStep then escape a p.2
  else if p.1 = .neg then (p.2,[.neg])
  else if p.1 = .conj then (p.2,[.conj])
  else if p.1 = .disj then (p.2,[.disj])
  else ([],[])

/-- One whole atom or one Boolean node; not a standalone syntax validator. -/
def chunk (p : Params) (code : TermTokens) : State :=
  List.casesOn code ([],[]) (fun t tail => head p (t,tail))

theorem head_primrec : Primrec₂ head := by
  have ht : Primrec (fun p : Params × (Encoding.Token × TermTokens) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun p : Params × (Encoding.Token × TermTokens) => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.eq))
    (emitPair_primrec.comp (Primrec.fst.pair (Primrec.const [Encoding.Token.eq])) hr)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.indexStep)) (escape_primrec.comp Primrec.fst hr)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg)) (hr.pair (Primrec.const [Encoding.Token.neg]))
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj)) (hr.pair (Primrec.const [Encoding.Token.conj]))
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.disj))
            (hr.pair (Primrec.const [Encoding.Token.disj])) (Primrec.const ([],[]))))))

theorem chunk_primrec : Primrec₂ chunk :=
  Primrec.list_casesOn Primrec.snd (Primrec.const ([],[]))
    (head_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem chunk_atom {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f)
    (a : Atom n) (rest : TermTokens) :
    chunk (n,xs) (CoreTranslation.encodeAtom a ++ rest) =
      (rest,CoreTranslation.encodeAtom (Yasuhara.Preprocessing.renameAtom f a)) := by
  cases a with
  | eq s t =>
    change emitPair ((n,xs),[.eq]) ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    rw [emitPair_encode xs f h]
    simp only [Yasuhara.Preprocessing.renameAtom,CoreTranslation.encodeAtom,List.cons_append,List.nil_append]
  | lt s t =>
    change emitPair ((n,xs),[.indexStep,.eq]) ((Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    rw [emitPair_encode xs f h]
    simp only [Yasuhara.Preprocessing.renameAtom,CoreTranslation.encodeAtom,List.cons_append,List.nil_append]
  | cong k hk s t =>
    change congruence (n,xs) ((Encoding.encodeIndex k ++ Encoding.encodeTerm s ++ Encoding.encodeTerm t) ++ rest) = _
    rw [congruence_encode xs f h]
    simp only [Yasuhara.Preprocessing.renameAtom,CoreTranslation.encodeAtom,List.cons_append,List.nil_append]

def advance (p : Params) (s : State) : State :=
  let c := chunk p s.1
  (c.1,s.2 ++ c.2)

def loop (p : Params) (fuel : ℕ) (s : State) : State :=
  Nat.rec (motive := fun _ => State) s (fun _ previous => advance p previous) fuel

theorem advance_primrec : Primrec₂ advance := by
  have hc : Primrec (fun p : Params × State => chunk p.1 p.2.1) :=
    chunk_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (Primrec.fst.comp hc).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp hc))

theorem loop_primrec : Primrec₂ (fun (p : Params × State) fuel => loop p.1 fuel p.2) := by
  have hs : Primrec₂ (fun (p : Params × State) (r : ℕ × State) => advance p.1 r.2) :=
    advance_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.snd hs

theorem loop_zero (p : Params) (s : State) : loop p 0 s = s := rfl

theorem loop_succ (p : Params) (fuel : ℕ) (s : State) :
    loop p (fuel+1) s = advance p (loop p fuel s) := rfl

theorem loop_succ_start (p : Params) (fuel : ℕ) (s : State) :
    loop p (fuel+1) s = loop p fuel (advance p s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change advance p (loop p (fuel+1) s) = advance p (loop p fuel (advance p s))
    rw [ih]

theorem loop_add (p : Params) (a b : ℕ) (s : State) :
    loop p (a+b) s = loop p b (loop p a s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advance p (loop p (a+b) s) = advance p (loop p b (loop p a s))
    rw [ih]

theorem advance_empty (p : Params) (out : TermTokens) : advance p ([],out) = ([],out) := by
  change ([],out ++ []) = ([],out)
  rw [List.append_nil]

theorem loop_empty (p : Params) (fuel : ℕ) (out : TermTokens) : loop p fuel ([],out) = ([],out) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [loop_succ,ih,advance_empty]

/-- Atom terms are consumed together, so this counts Boolean/atom nodes only. -/
def nodes {n : ℕ} : QF n → ℕ
  | .atom _ => 1
  | .top => 1
  | .bot => 1
  | .neg p => nodes p + 1
  | .conj p q => (nodes p + nodes q) + 1
  | .disj p q => (nodes p + nodes q) + 1

theorem nodes_le_coreSize {n : ℕ} (q : QF n) : nodes q ≤ CoreTranslation.coreSize (qfToCore q) := by
  induction q with
  | atom a => cases a <;> simp [nodes,qfToCore,CoreTranslation.coreSize,CoreTranslation.atomSize] <;> omega
  | top => exact Nat.le_refl _
  | bot => exact Nat.le_refl _
  | neg p ih => simp only [nodes,qfToCore,CoreTranslation.coreSize]; omega
  | conj p q hp hq => simp only [nodes,qfToCore,CoreTranslation.coreSize]; omega
  | disj p q hp hq => simp only [nodes,qfToCore,CoreTranslation.coreSize]; omega

theorem nodes_le_length {n : ℕ} (q : QF n) : nodes q ≤ (YasuharaUniformBranches.qfCode q).length :=
  Nat.le_trans (nodes_le_coreSize q) (CoreTranslation.coreSize_le_length (qfToCore q))

/-- Exact output with arbitrary input suffix and arbitrary output prefix. -/
theorem loop_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f)
    (q : QF n) (rest out : TermTokens) :
    loop (n,xs) (nodes q) (YasuharaUniformBranches.qfCode q ++ rest,out) =
      (rest,out ++ YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF f q)) := by
  induction q generalizing rest out with
  | atom a =>
    change advance (n,xs) (CoreTranslation.encodeAtom a ++ rest,out) = _
    unfold advance
    rw [chunk_atom xs f h]
    rfl
  | top => rfl
  | bot => rfl
  | neg p ih =>
    rw [show nodes (QF.neg p) = nodes p + 1 from rfl,loop_succ_start]
    change loop (n,xs) (nodes p) (YasuharaUniformBranches.qfCode p ++ rest,out ++ [.neg]) = _
    rw [ih]
    simp only [Yasuhara.Preprocessing.renameQF,YasuharaUniformBranches.qfCode,qfToCore,CoreTranslation.encodeCore,
      List.append_assoc,List.cons_append,List.nil_append]
  | conj p q hp hq =>
    rw [show nodes (QF.conj p q) = (nodes p + nodes q)+1 from rfl,loop_succ_start,loop_add]
    change loop (n,xs) (nodes q)
      (loop (n,xs) (nodes p) ((YasuharaUniformBranches.qfCode p ++ YasuharaUniformBranches.qfCode q) ++ rest,out ++ [.conj])) = _
    rw [List.append_assoc,hp,hq]
    simp only [Yasuhara.Preprocessing.renameQF,YasuharaUniformBranches.qfCode,qfToCore,CoreTranslation.encodeCore,
      List.append_assoc,List.cons_append,List.nil_append]
  | disj p q hp hq =>
    rw [show nodes (QF.disj p q) = (nodes p + nodes q)+1 from rfl,loop_succ_start,loop_add]
    change loop (n,xs) (nodes q)
      (loop (n,xs) (nodes p) ((YasuharaUniformBranches.qfCode p ++ YasuharaUniformBranches.qfCode q) ++ rest,out ++ [.disj])) = _
    rw [List.append_assoc,hp,hq]
    simp only [Yasuhara.Preprocessing.renameQF,YasuharaUniformBranches.qfCode,qfToCore,CoreTranslation.encodeCore,
      List.append_assoc,List.cons_append,List.nil_append]

theorem loop_sufficient {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f)
    (q : QF n) (fuel : ℕ) (hf : nodes q ≤ fuel) :
    loop (n,xs) fuel (YasuharaUniformBranches.qfCode q,[]) = ([],YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF f q)) := by
  have he : fuel = nodes q + (fuel - nodes q) := by omega
  rw [he,loop_add]
  have hq := loop_encode xs f h q [] []
  simp only [List.append_nil,List.nil_append] at hq
  rw [hq,loop_empty]

/-- Input length bounds the number of chunks, regardless of output growth. -/
def transform (p : Params) (tokens : TermTokens) : TermTokens :=
  (loop p tokens.length (tokens,[])).2

theorem transform_primrec : Primrec₂ transform :=
  Primrec.snd.comp (loop_primrec.comp
    (Primrec.fst.pair (Primrec.snd.pair (Primrec.const ([] : TermTokens))))
    (Primrec.list_length.comp Primrec.snd))

theorem transform_exact {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    transform (n,xs) (YasuharaUniformBranches.qfCode q) = YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF f q) := by
  unfold transform
  rw [loop_sufficient xs f h q _ (nodes_le_length q)]

theorem renameQF_primrec {n m : ℕ} (f : Fin n → Fin m) : Primrec (Yasuhara.Preprocessing.renameQF f) := by
  apply qf_primrec_of_tokens
  have hc : Primrec (@YasuharaUniformBranches.qfCode n) := (core_token_encode_primrec n).comp (qfToCore_primrec n)
  exact Primrec.of_eq (transform_primrec.comp (Primrec.const (n,YasuharaRenaming.mapCode f)) hc)
    (fun q => transform_exact _ f (YasuharaRenaming.mapCode_represents f) q)

/-- Canonical outer packing plus complete source-scope QF validation. -/
def checkedQF (n code : ℕ) : Option TermTokens :=
  (YasuharaUniformNormalization.canonicalTokens code).bind (YasuharaUniformBranches.validateQF n)

theorem checkedQF_primrec : Primrec₂ checkedQF :=
  Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)
    (YasuharaUniformBranches.validateQF_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem checkedQF_encode {n : ℕ} (q : QF n) : checkedQF n (Encodable.encode q) = some (YasuharaUniformBranches.qfCode q) := by
  unfold checkedQF
  rw [qf_encode_eq,YasuharaUniformNormalization.canonicalTokens_pack]
  change YasuharaUniformBranches.validateQF n (YasuharaUniformBranches.qfCode q) = _
  rw [YasuharaUniformBranches.validateQF_restore]
  change (YasuharaUniformNormalization.scopeQFDecode n (CoreTranslation.encodeCore (qfToCore q))).map
    YasuharaUniformBranches.qfCode = some (YasuharaUniformBranches.qfCode q)
  rw [YasuharaUniformNormalization.scopeQFDecode_encode]
  rfl

theorem checkedQF_sound (n code : ℕ) (tokens : TermTokens) (h : checkedQF n code = some tokens) :
    ∃ q : QF n,Encodable.encode q = code ∧ YasuharaUniformBranches.qfCode q = tokens := by
  cases hc : YasuharaUniformNormalization.canonicalTokens code with
  | none => simp [checkedQF,hc] at h
  | some raw =>
    have hd : (YasuharaUniformNormalization.scopeQFDecode n raw).map YasuharaUniformBranches.qfCode = some tokens := by
      simpa only [checkedQF,hc,Option.bind_some,YasuharaUniformBranches.validateQF_restore] using h
    cases hq : YasuharaUniformNormalization.scopeQFDecode n raw with
    | none => simp [hq] at hd
    | some q =>
      have he := YasuharaUniformNormalization.scopeQFDecode_sound n raw q hq
      refine ⟨q,?_,?_⟩
      · rw [qf_encode_eq,he]
        exact YasuharaUniformNormalization.canonicalTokens_sound code raw hc
      · rw [hq] at hd
        change some (YasuharaUniformBranches.qfCode q) = some tokens at hd
        exact Option.some.inj hd

def number (p : Request) : Option ℕ :=
  if YasuharaRenaming.validMap p.1 p.2.1 = true then
    (checkedQF p.1.1 p.2.2).map (fun tokens => pack (transform (p.1.1,p.2.1) tokens))
  else none

theorem number_primrec : Primrec number := by
  have hv : Primrec (fun p : Request => YasuharaRenaming.validMap p.1 p.2.1) :=
    YasuharaRenaming.validMap_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun p : Request × TermTokens => (p.1.1.1,p.1.2.1)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec₂ (fun (p : Request) tokens => pack (transform (p.1.1,p.2.1) tokens)) :=
    pack_primrec.comp (transform_primrec.comp hp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true))
    (Primrec.option_map (checkedQF_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hs)
    (Primrec.const none)

theorem number_computable : Computable number := number_primrec.to_comp

theorem number_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    number ((n,m),xs,Encodable.encode q) = some (Encodable.encode (Yasuhara.Preprocessing.renameQF f q)) := by
  have hv := YasuharaRenaming.validMap_represents xs f h
  unfold number
  simp only [hv,ite_true,checkedQF_encode]
  change some (pack (transform (n,xs) (YasuharaUniformBranches.qfCode q))) = some (pack (YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF f q)))
  rw [transform_exact xs f h]

theorem number_sound (p : Request) (out : ℕ) (h : number p = some out) :
    ∃ f : Fin p.1.1 → Fin p.1.2,YasuharaRenaming.Represents p.2.1 f ∧ ∃ q : QF p.1.1,
      Encodable.encode q = p.2.2 ∧ out = Encodable.encode (Yasuhara.Preprocessing.renameQF f q) := by
  by_cases hv : YasuharaRenaming.validMap p.1 p.2.1 = true
  · obtain ⟨f,hf⟩ := (YasuharaRenaming.validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    cases hd : checkedQF p.1.1 p.2.2 with
    | none => simp [number,hv,hd] at h
    | some tokens =>
      obtain ⟨q,hq,_⟩ := checkedQF_sound _ _ _ hd
      refine ⟨f,hf,q,hq,?_⟩
      have he := number_encode p.2.1 f hf q
      rw [hq] at he
      exact (Option.some.inj (he.symm.trans h)).symm
  · simp [number,hv] at h

theorem number_decode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    (number ((n,m),xs,Encodable.encode q)).bind (Encodable.decode (α := QF m)) =
      some (Yasuhara.Preprocessing.renameQF f q) := by
  rw [number_encode xs f h q]
  exact Encodable.encodek _

theorem number_decode_formula {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    (number ((n,m),xs,Encodable.encode q)).bind (Encodable.decode (α := Formula m)) =
      some (qfToCore (Yasuhara.Preprocessing.renameQF f q)) := by
  rw [number_encode xs f h q]
  change Encodable.decode (α := Formula m) (Encodable.encode (qfToCore (Yasuhara.Preprocessing.renameQF f q))) = _
  exact Encodable.encodek _

theorem number_accepts_iff (p : Request) :
    (∃ out,number p = some out) ↔
      YasuharaRenaming.validMap p.1 p.2.1 = true ∧ ∃ q : QF p.1.1,Encodable.encode q = p.2.2 := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨f,hf,q,hq,_⟩ := number_sound p out h
    exact ⟨YasuharaRenaming.validMap_represents _ _ hf,q,hq⟩
  · rintro ⟨hv,q,hq⟩
    obtain ⟨f,hf⟩ := (YasuharaRenaming.validMap_exists p.1.1 p.1.2 p.2.1).mp hv
    refine ⟨Encodable.encode (Yasuhara.Preprocessing.renameQF f q),?_⟩
    have he := number_encode p.2.1 f hf q
    simpa only [hq] using he

theorem number_reject_map (p : Request) (h : YasuharaRenaming.validMap p.1 p.2.1 ≠ true) :
    number p = none := by simp [number,h]

theorem number_reject_qf (p : Request) (h : Encodable.decode (α := QF p.1.1) p.2.2 = none) :
    number p = none := by
  cases hn : number p with
  | none => rfl
  | some out =>
    obtain ⟨f,hf,q,hq,_⟩ := number_sound p out hn
    rw [← hq,Encodable.encodek] at h
    cases h

theorem number_semantics (p : Request) (out : ℕ) (h : number p = some out) (ρ : Env p.1.2) :
    ∃ f : Fin p.1.1 → Fin p.1.2,YasuharaRenaming.Represents p.2.1 f ∧ ∃ q : QF p.1.1,Encodable.encode q = p.2.2 ∧
      Encodable.decode (α := QF p.1.2) out = some (Yasuhara.Preprocessing.renameQF f q) ∧
      ((Yasuhara.Preprocessing.renameQF f q).eval ρ ↔ q.eval (fun i => ρ (f i))) := by
  obtain ⟨f,hf,q,hq,ho⟩ := number_sound p out h
  refine ⟨f,hf,q,hq,?_,Yasuhara.Preprocessing.renameQF_correct f q ρ⟩
  rw [ho]
  exact Encodable.encodek _

/-- The same scanner can process a matrix after a binder-map extension. -/
theorem lifted_number_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF (n+1)) :
    number ((n+1,m+1),YasuharaRenaming.liftCode xs,Encodable.encode q) =
      some (Encodable.encode (Yasuhara.Preprocessing.renameQF (Yasuhara.Preprocessing.liftMap f) q)) :=
  number_encode _ _ (YasuharaRenaming.liftCode_represents xs f h) q

theorem weakening_semantics {n : ℕ} (q : QF n) (x : ℕ) (ρ : Env n) :
    (Yasuhara.Preprocessing.renameQF Fin.succ q).eval (push x ρ) ↔ q.eval ρ :=
  Yasuhara.Preprocessing.renameQF_lift q x ρ

theorem nested_negations {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    (number ((n,m),xs,Encodable.encode (QF.neg (QF.neg q)))).bind (Encodable.decode (α := QF m)) =
      some (QF.neg (QF.neg (Yasuhara.Preprocessing.renameQF f q))) :=
  number_decode xs f h (QF.neg (QF.neg q))

theorem duplicate_disjuncts {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (q : QF n) :
    (number ((n,m),xs,Encodable.encode (QF.disj q q))).bind (Encodable.decode (α := QF m)) =
      some (QF.disj (Yasuhara.Preprocessing.renameQF f q) (Yasuhara.Preprocessing.renameQF f q)) :=
  number_decode xs f h (QF.disj q q)

theorem zero_scope_truth : number ((0,0),[],Encodable.encode (QF.top : QF 0)) =
    some (Encodable.encode (QF.top : QF 0)) := by
  exact number_encode [] (fun i => Fin.elim0 i) ⟨rfl,fun i => Fin.elim0 i⟩ QF.top

theorem zero_scope_falsehood : number ((0,0),[],Encodable.encode (QF.bot : QF 0)) =
    some (Encodable.encode (QF.bot : QF 0)) := by
  exact number_encode [] (fun i => Fin.elim0 i) ⟨rfl,fun i => Fin.elim0 i⟩ QF.bot

theorem impossible_target (code : ℕ) : number ((1,0),[0],code) = none := by
  apply number_reject_map
  change YasuharaRenaming.validMap (1,0) [0] ≠ true
  decide

theorem unused_bad_image : number ((2,1),[0,1],Encodable.encode (QF.top : QF 2)) = none := by
  apply number_reject_map
  decide

theorem wrong_map_length (code : ℕ) : number ((1,2),[0,1],code) = none := by
  apply number_reject_map
  change YasuharaRenaming.validMap (1,2) [0,1] ≠ true
  decide

theorem noninjective_example :
    (number ((2,1),[0,0],Encodable.encode (QF.atom (.eq (.var 0) (.var 1)) : QF 2))).bind
      (Encodable.decode (α := QF 1)) = some (QF.atom (.eq (.var 0) (.var 0))) := by
  have h : YasuharaRenaming.Represents [0,0] (fun _ : Fin 2 => (0 : Fin 1)) := by
    refine ⟨rfl,?_⟩
    intro i
    fin_cases i <;> rfl
  exact number_decode [0,0] (fun _ => (0 : Fin 1)) h (QF.atom (.eq (.var 0) (.var 1)))

theorem modulus_one_retained {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m) (h : YasuharaRenaming.Represents xs f) (s t : Term n) :
    (number ((n,m),xs,Encodable.encode (QF.atom (.cong 1 (by omega) s t)))).bind
      (Encodable.decode (α := QF m)) = some (QF.atom (.cong 1 (by omega) (s.rename f) (t.rename f))) :=
  number_decode xs f h (QF.atom (.cong 1 (by omega) s t))

end YuTong.Presburger.ComputabilityFoundation.YasuharaQFRenaming
