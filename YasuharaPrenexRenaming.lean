module

public import YasuharaQFRenaming

/-!
Primitive-recursive representation and exact renaming of historical Prenex.
A Boolean list stores the outer-to-inner prefix (false = exists, true = forall).
The matrix uses the existing QF token encoding at scope n + prefix length.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaPrenexRenaming

abbrev Code := List Bool × TermTokens
abbrev Params := ℕ × YasuharaRenaming.MapCode
abbrev Request := YasuharaRenaming.Request

def pushCode (b : Bool) (c : Code) : Code := (b :: c.1,c.2)

def code : {n : ℕ} → Yasuhara.Preprocessing.Prenex n → Code
  | _, .matrix q => ([],YasuharaUniformBranches.qfCode q)
  | _, .ex p => pushCode false (code p)
  | _, .all p => pushCode true (code p)

/-- Only the terminal matrix is parsed, at the scope induced by the prefix. -/
def restorePrefix : (bs : List Bool) → (n : ℕ) → TermTokens → Option (Yasuhara.Preprocessing.Prenex n)
  | [], n, ts => (YasuharaUniformNormalization.scopeQFDecode n ts).map Yasuhara.Preprocessing.Prenex.matrix
  | b :: bs, n, ts => (restorePrefix bs (n+1) ts).map
      (fun p => if b then Yasuhara.Preprocessing.Prenex.all p else Yasuhara.Preprocessing.Prenex.ex p)

def restore (n : ℕ) (c : Code) : Option (Yasuhara.Preprocessing.Prenex n) := restorePrefix c.1 n c.2

def valid (n : ℕ) (c : Code) : Bool :=
  YasuharaUniformNormalization.scopeQFValid (n+c.1.length) c.2

theorem valid_primrec : Primrec₂ valid :=
  YasuharaUniformNormalization.scopeQFValid_primrec.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)

theorem valid_push (n : ℕ) (b : Bool) (c : Code) : valid n (pushCode b c) = valid (n+1) c := by
  have he : n + (c.1.length+1) = (n+1) + c.1.length := by omega
  simp only [valid,pushCode,List.length_cons,he]

theorem valid_code : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) → valid n (code p) = true
  | _, .matrix q => by
    change YasuharaUniformNormalization.scopeQFValid _ (CoreTranslation.encodeCore (qfToCore q)) = true
    exact YasuharaUniformNormalization.scopeQFValid_encode q
  | _, .ex p => by
    rw [code,valid_push]
    exact valid_code p
  | _, .all p => by
    rw [code,valid_push]
    exact valid_code p

theorem restore_code : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) → restore n (code p) = some p
  | _, .matrix q => by
    change (YasuharaUniformNormalization.scopeQFDecode _ (CoreTranslation.encodeCore (qfToCore q))).map _ = _
    rw [YasuharaUniformNormalization.scopeQFDecode_encode]
    rfl
  | _, .ex p => by
    change (restore _ (code p)).map Yasuhara.Preprocessing.Prenex.ex = _
    rw [restore_code p]
    rfl
  | _, .all p => by
    change (restore _ (code p)).map Yasuhara.Preprocessing.Prenex.all = _
    rw [restore_code p]
    rfl

theorem restorePrefix_sound (bs : List Bool) (n : ℕ) (ts : TermTokens)
    (p : Yasuhara.Preprocessing.Prenex n) (h : restorePrefix bs n ts = some p) : code p = (bs,ts) := by
  induction bs generalizing n with
  | nil =>
    cases hq : YasuharaUniformNormalization.scopeQFDecode n ts with
    | none => simp [restorePrefix,hq] at h
    | some q =>
      have hp : Yasuhara.Preprocessing.Prenex.matrix q = p := by
        apply Option.some.inj
        simpa only [restorePrefix,hq,Option.map_some] using h
      rw [← hp]
      change ([],CoreTranslation.encodeCore (qfToCore q)) = ([],ts)
      rw [YasuharaUniformNormalization.scopeQFDecode_sound n ts q hq]
  | cons b bs ih =>
    cases ht : restorePrefix bs (n+1) ts with
    | none => simp [restorePrefix,ht] at h
    | some q =>
      have hq := ih (n+1) q ht
      cases b with
      | false =>
        have hp : Yasuhara.Preprocessing.Prenex.ex q = p := by simpa [restorePrefix,ht] using h
        rw [← hp]
        change pushCode false (code q) = _
        rw [hq]
        rfl
      | true =>
        have hp : Yasuhara.Preprocessing.Prenex.all q = p := by simpa [restorePrefix,ht] using h
        rw [← hp]
        change pushCode true (code q) = _
        rw [hq]
        rfl

theorem restore_sound (n : ℕ) (c : Code) (p : Yasuhara.Preprocessing.Prenex n)
    (h : restore n c = some p) : code p = c :=
  restorePrefix_sound c.1 n c.2 p h

theorem restore_exists (n : ℕ) (c : Code) (h : valid n c = true) :
    ∃ p,restore n c = some p := by
  rcases c with ⟨bs,ts⟩
  induction bs generalizing n with
  | nil =>
    have hv : YasuharaUniformNormalization.scopeQFValid n ts = true := h
    rw [YasuharaUniformNormalization.scopeQFValid_isSome] at hv
    cases hq : YasuharaUniformNormalization.scopeQFDecode n ts with
    | none => simp [hq] at hv
    | some q =>
      refine ⟨Yasuhara.Preprocessing.Prenex.matrix q,?_⟩
      simp [restore,restorePrefix,hq]
  | cons b bs ih =>
    have hv : valid (n+1) (bs,ts) = true := by
      rw [← valid_push n b (bs,ts)]
      exact h
    obtain ⟨q,hq⟩ := ih (n+1) hv
    cases b with
    | false =>
      refine ⟨Yasuhara.Preprocessing.Prenex.ex q,?_⟩
      change (restore (n+1) (bs,ts)).map Yasuhara.Preprocessing.Prenex.ex = _
      rw [hq]
      rfl
    | true =>
      refine ⟨Yasuhara.Preprocessing.Prenex.all q,?_⟩
      change (restore (n+1) (bs,ts)).map Yasuhara.Preprocessing.Prenex.all = _
      rw [hq]
      rfl

theorem valid_iff_code (n : ℕ) (c : Code) :
    valid n c = true ↔ ∃ p : Yasuhara.Preprocessing.Prenex n,code p = c := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := restore_exists n c h
    exact ⟨p,restore_sound n c p hp⟩
  · rintro ⟨p,hp⟩
    rw [← hp]
    exact valid_code p

theorem code_injective (n : ℕ) : Function.Injective (@code n) := by
  intro p q h
  have he := congrArg (restore n) h
  rw [restore_code,restore_code] at he
  exact Option.some.inj he

def Valid (n : ℕ) (c : Code) : Prop := valid n c = true

instance validDecidable (n : ℕ) (c : Code) : Decidable (Valid n c) :=
  inferInstanceAs (Decidable (valid n c = true))

theorem Valid_primrec (n : ℕ) : PrimrecPred (Valid n) :=
  Primrec.eq.comp (valid_primrec.comp (Primrec.const n) Primrec.id) (Primrec.const true)

instance validPrimcodable (n : ℕ) : Primcodable {c : Code // Valid n c} :=
  Primcodable.subtype (Valid_primrec n)

/-- The default is unreachable on validated descriptors. -/
def fromCode (n : ℕ) (c : Code) : Yasuhara.Preprocessing.Prenex n :=
  (restore n c).getD (.matrix .bot)

theorem fromCode_code {n : ℕ} (p : Yasuhara.Preprocessing.Prenex n) : fromCode n (code p) = p := by
  unfold fromCode
  rw [restore_code]
  rfl

theorem code_fromCode (n : ℕ) (c : Code) (h : Valid n c) : code (fromCode n c) = c := by
  obtain ⟨p,hp⟩ := restore_exists n c h
  unfold fromCode
  rw [hp]
  exact restore_sound n c p hp

def prenexEquiv (n : ℕ) : Yasuhara.Preprocessing.Prenex n ≃ {c : Code // Valid n c} where
  toFun p := ⟨code p,valid_code p⟩
  invFun c := fromCode n c.val
  left_inv := fromCode_code
  right_inv c := Subtype.ext (code_fromCode n c.val c.property)

instance prenexPrimcodable (n : ℕ) : Primcodable (Yasuhara.Preprocessing.Prenex n) :=
  Primcodable.ofEquiv {c : Code // Valid n c} (prenexEquiv n)

theorem code_encode {n : ℕ} (p : Yasuhara.Preprocessing.Prenex n) :
    Encodable.encode (code p) = Encodable.encode p := rfl

theorem code_primrec (n : ℕ) : Primrec (@code n) := by
  have he : Primrec (prenexEquiv n) := Primrec.of_equiv
  exact Primrec.subtype_val.comp he

def liftMany (k : ℕ) (xs : YasuharaRenaming.MapCode) : YasuharaRenaming.MapCode :=
  Nat.rec (motive := fun _ => YasuharaRenaming.MapCode) xs (fun _ ys => YasuharaRenaming.liftCode ys) k

theorem liftMany_primrec : Primrec₂ (fun xs k => liftMany k xs) := by
  have hs : Primrec₂ (fun (_ : YasuharaRenaming.MapCode) (p : ℕ × YasuharaRenaming.MapCode) =>
      YasuharaRenaming.liftCode p.2) := YasuharaRenaming.liftCode_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem liftMany_zero (xs : YasuharaRenaming.MapCode) : liftMany 0 xs = xs := rfl

theorem liftMany_succ (k : ℕ) (xs : YasuharaRenaming.MapCode) :
    liftMany (k+1) xs = YasuharaRenaming.liftCode (liftMany k xs) := rfl

theorem liftMany_succ_start (k : ℕ) (xs : YasuharaRenaming.MapCode) :
    liftMany (k+1) xs = liftMany k (YasuharaRenaming.liftCode xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change YasuharaRenaming.liftCode (liftMany (k+1) xs) =
      YasuharaRenaming.liftCode (liftMany k (YasuharaRenaming.liftCode xs))
    rw [ih]

/-- Lift through the entire prefix before applying the exact QF transformer. -/
def renameCode (p : Params) (c : Code) : Code :=
  (c.1,YasuharaQFRenaming.transform (p.1+c.1.length,liftMany c.1.length p.2) c.2)

theorem renameCode_primrec : Primrec₂ renameCode := by
  have hl : Primrec (fun p : Params × Code => p.2.1.length) := Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun p : Params × Code => (p.1.1+p.2.1.length,liftMany p.2.1.length p.1.2)) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) hl).pair
      (liftMany_primrec.comp (Primrec.snd.comp Primrec.fst) hl)
  exact (Primrec.fst.comp Primrec.snd).pair
    (YasuharaQFRenaming.transform_primrec.comp hp (Primrec.snd.comp Primrec.snd))

theorem renameCode_push (p : Params) (b : Bool) (c : Code) :
    renameCode p (pushCode b c) = pushCode b (renameCode (p.1+1,YasuharaRenaming.liftCode p.2) c) := by
  have he : p.1 + (c.1.length+1) = (p.1+1) + c.1.length := by omega
  simp only [renameCode,pushCode,List.length_cons,liftMany_succ_start,he]

theorem renameCode_exact : {n m : ℕ} → (xs : YasuharaRenaming.MapCode) → (f : Fin n → Fin m) →
    YasuharaRenaming.Represents xs f → (p : Yasuhara.Preprocessing.Prenex n) →
    renameCode (n,xs) (code p) = code (p.rename f)
  | n, _, xs, f, h, .matrix q => by
    change ([],YasuharaQFRenaming.transform (n,xs) (YasuharaUniformBranches.qfCode q)) =
      ([],YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF f q))
    rw [YasuharaQFRenaming.transform_exact xs f h]
  | _, _, xs, f, h, .ex p => by
    change renameCode (_,xs) (pushCode false (code p)) = pushCode false (code (p.rename (Yasuhara.Preprocessing.liftMap f)))
    rw [renameCode_push,renameCode_exact _ _ (YasuharaRenaming.liftCode_represents xs f h) p]
  | _, _, xs, f, h, .all p => by
    change renameCode (_,xs) (pushCode true (code p)) = pushCode true (code (p.rename (Yasuhara.Preprocessing.liftMap f)))
    rw [renameCode_push,renameCode_exact _ _ (YasuharaRenaming.liftCode_represents xs f h) p]

theorem rename_primrec {n m : ℕ} (f : Fin n → Fin m) : Primrec (fun p : Yasuhara.Preprocessing.Prenex n => p.rename f) := by
  apply Primrec.encode_iff.mp
  have hr : Primrec (fun p : Yasuhara.Preprocessing.Prenex n => Encodable.encode (renameCode (n,YasuharaRenaming.mapCode f) (code p))) :=
    Primrec.encode.comp (renameCode_primrec.comp (Primrec.const (n,YasuharaRenaming.mapCode f)) (code_primrec n))
  exact Primrec.of_eq hr (fun p => by
    rw [renameCode_exact _ f (YasuharaRenaming.mapCode_represents f) p,code_encode])

theorem renameCode_prefix (p : Params) (c : Code) : (renameCode p c).1 = c.1 := rfl

theorem code_binders : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) → (code p).1.length = p.binders
  | _, .matrix _ => rfl
  | _, .ex p => by simpa [code,pushCode,Yasuhara.Preprocessing.Prenex.binders,Nat.add_comm] using congrArg Nat.succ (code_binders p)
  | _, .all p => by simpa [code,pushCode,Yasuhara.Preprocessing.Prenex.binders,Nat.add_comm] using congrArg Nat.succ (code_binders p)

theorem rename_binders {n m : ℕ} (f : Fin n → Fin m) (p : Yasuhara.Preprocessing.Prenex n) :
    (p.rename f).binders = p.binders := by
  rw [← code_binders,← renameCode_exact _ f (YasuharaRenaming.mapCode_represents f) p,renameCode_prefix,code_binders]

/-- Rendering just prefixes the unchanged ordered binder tags. -/
def renderCode (c : Code) : TermTokens :=
  c.1.foldr (fun b ts => (if b then Encoding.Token.all else Encoding.Token.ex) :: ts) c.2

theorem renderCode_primrec : Primrec renderCode := by
  have hs : Primrec₂ (fun (_ : Code) (p : Bool × TermTokens) =>
      (if p.1 then Encoding.Token.all else Encoding.Token.ex) :: p.2) :=
    Primrec.list_cons.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const Encoding.Token.all) (Primrec.const Encoding.Token.ex))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst Primrec.snd hs

theorem qf_render {n : ℕ} (q : QF n) : qfToCore q = Yasuhara.Step9.embedQF q := by
  induction q <;> simp_all [qfToCore,Yasuhara.Step9.embedQF]

theorem renderCode_exact : {n : ℕ} → (p : Yasuhara.Preprocessing.Prenex n) →
    renderCode (code p) = CoreTranslation.encodeCore p.render
  | _, .matrix q => by
    change CoreTranslation.encodeCore (qfToCore q) = CoreTranslation.encodeCore (Yasuhara.Step9.embedQF q)
    rw [qf_render]
  | _, .ex p => by
    change Encoding.Token.ex :: renderCode (code p) = Encoding.Token.ex :: CoreTranslation.encodeCore p.render
    rw [renderCode_exact p]
  | _, .all p => by
    change Encoding.Token.all :: renderCode (code p) = Encoding.Token.all :: CoreTranslation.encodeCore p.render
    rw [renderCode_exact p]

theorem render_primrec (n : ℕ) : Primrec (@Yasuhara.Preprocessing.Prenex.render n) := by
  apply Primrec.encode_iff.mp
  exact Primrec.of_eq (pack_primrec.comp (renderCode_primrec.comp (code_primrec n)))
    (fun p => by rw [renderCode_exact]; rfl)

/-- Descriptor decoding checks the canonical numeric packing as well. -/
def canonical (input : ℕ) : Option Code :=
  (Encodable.decode input).bind (fun c => if Encodable.encode c = input then some c else none)

theorem canonical_primrec : Primrec canonical := by
  have hs : Primrec₂ (fun (input : ℕ) (c : Code) =>
      if Encodable.encode c = input then some c else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind Primrec.decode hs

theorem canonical_encode (c : Code) : canonical (Encodable.encode c) = some c := by
  simp [canonical,Encodable.encodek]

theorem canonical_sound (input : ℕ) (c : Code) (h : canonical input = some c) : Encodable.encode c = input := by
  cases hd : Encodable.decode (α := Code) input with
  | none => simp [canonical,hd] at h
  | some d =>
    by_cases he : Encodable.encode d = input
    · have hc : d = c := by simpa [canonical,hd,he] using h
      simpa only [hc] using he
    · simp [canonical,hd,he] at h

def checked (n input : ℕ) : Option Code :=
  (canonical input).bind (fun c => if valid n c = true then some c else none)

theorem checked_primrec : Primrec₂ checked := by
  have hs : Primrec₂ (fun (a : ℕ × ℕ) (c : Code) => if valid a.1 c = true then some c else none) :=
    Primrec.ite (Primrec.eq.comp (valid_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.option_bind (canonical_primrec.comp Primrec.snd) hs

theorem checked_encode {n : ℕ} (p : Yasuhara.Preprocessing.Prenex n) :
    checked n (Encodable.encode p) = some (code p) := by
  rw [← code_encode p]
  simp [checked,canonical_encode,valid_code]

theorem checked_sound (n input : ℕ) (c : Code) (h : checked n input = some c) :
    ∃ p : Yasuhara.Preprocessing.Prenex n,Encodable.encode p = input ∧ code p = c := by
  cases hc : canonical input with
  | none => simp [checked,hc] at h
  | some d =>
    by_cases hv : valid n d = true
    · have he : d = c := by simpa [checked,hc,hv] using h
      obtain ⟨p,hp⟩ := (valid_iff_code n d).mp hv
      refine ⟨p,?_,hp.trans he⟩
      rw [← code_encode,hp]
      exact canonical_sound input d hc
    · simp [checked,hc,hv] at h

def number (r : Request) : Option ℕ :=
  if YasuharaRenaming.validMap r.1 r.2.1 = true then
    (checked r.1.1 r.2.2).map (fun c => Encodable.encode (renameCode (r.1.1,r.2.1) c))
  else none

theorem number_primrec : Primrec number := by
  have hv : Primrec (fun r : Request => YasuharaRenaming.validMap r.1 r.2.1) :=
    YasuharaRenaming.validMap_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun r : Request × Code => (r.1.1.1,r.1.2.1)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec₂ (fun (r : Request) (c : Code) => Encodable.encode (renameCode (r.1.1,r.2.1) c)) :=
    Primrec.encode.comp (renameCode_primrec.comp hp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hv (Primrec.const true))
    (Primrec.option_map (checked_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) hs)
    (Primrec.const none)

theorem number_computable : Computable number := number_primrec.to_comp

theorem number_encode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m)
    (h : YasuharaRenaming.Represents xs f) (p : Yasuhara.Preprocessing.Prenex n) :
    number ((n,m),xs,Encodable.encode p) = some (Encodable.encode (p.rename f)) := by
  have hv := YasuharaRenaming.validMap_represents xs f h
  unfold number
  simp only [hv,ite_true,checked_encode]
  change some (Encodable.encode (renameCode (n,xs) (code p))) = _
  rw [renameCode_exact xs f h,code_encode]

theorem number_sound (r : Request) (out : ℕ) (h : number r = some out) :
    ∃ f : Fin r.1.1 → Fin r.1.2,YasuharaRenaming.Represents r.2.1 f ∧
      ∃ p : Yasuhara.Preprocessing.Prenex r.1.1,Encodable.encode p = r.2.2 ∧ out = Encodable.encode (p.rename f) := by
  by_cases hv : YasuharaRenaming.validMap r.1 r.2.1 = true
  · obtain ⟨f,hf⟩ := (YasuharaRenaming.validMap_exists r.1.1 r.1.2 r.2.1).mp hv
    cases hd : checked r.1.1 r.2.2 with
    | none => simp [number,hv,hd] at h
    | some c =>
      obtain ⟨p,hp,_⟩ := checked_sound _ _ _ hd
      refine ⟨f,hf,p,hp,?_⟩
      have he := number_encode r.2.1 f hf p
      rw [hp] at he
      exact (Option.some.inj (he.symm.trans h)).symm
  · simp [number,hv] at h

theorem number_decode {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m)
    (h : YasuharaRenaming.Represents xs f) (p : Yasuhara.Preprocessing.Prenex n) :
    (number ((n,m),xs,Encodable.encode p)).bind (Encodable.decode (α := Yasuhara.Preprocessing.Prenex m)) =
      some (p.rename f) := by
  rw [number_encode xs f h p]
  exact Encodable.encodek _

theorem number_accepts_iff (r : Request) :
    (∃ out,number r = some out) ↔ YasuharaRenaming.validMap r.1 r.2.1 = true ∧
      ∃ p : Yasuhara.Preprocessing.Prenex r.1.1,Encodable.encode p = r.2.2 := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨f,hf,p,hp,_⟩ := number_sound r out h
    exact ⟨YasuharaRenaming.validMap_represents _ _ hf,p,hp⟩
  · rintro ⟨hv,p,hp⟩
    obtain ⟨f,hf⟩ := (YasuharaRenaming.validMap_exists r.1.1 r.1.2 r.2.1).mp hv
    refine ⟨Encodable.encode (p.rename f),?_⟩
    have he := number_encode r.2.1 f hf p
    simpa only [hp] using he

theorem number_reject_map (r : Request) (h : YasuharaRenaming.validMap r.1 r.2.1 ≠ true) :
    number r = none := by simp [number,h]

theorem number_reject_decode (r : Request) (h : Encodable.decode (α := Yasuhara.Preprocessing.Prenex r.1.1) r.2.2 = none) :
    number r = none := by
  cases hn : number r with
  | none => rfl
  | some out =>
    obtain ⟨f,hf,p,hp,_⟩ := number_sound r out hn
    rw [← hp,Encodable.encodek] at h
    cases h

theorem number_semantics (r : Request) (out : ℕ) (h : number r = some out) (ρ : Env r.1.2) :
    ∃ f : Fin r.1.1 → Fin r.1.2,YasuharaRenaming.Represents r.2.1 f ∧
      ∃ p : Yasuhara.Preprocessing.Prenex r.1.1,Encodable.encode p = r.2.2 ∧
        Encodable.decode (α := Yasuhara.Preprocessing.Prenex r.1.2) out = some (p.rename f) ∧
        ((p.rename f).eval ρ ↔ p.eval (fun i => ρ (f i))) := by
  obtain ⟨f,hf,p,hp,ho⟩ := number_sound r out h
  refine ⟨f,hf,p,hp,?_,Yasuhara.Preprocessing.Prenex.rename_correct f p ρ⟩
  rw [ho]
  exact Encodable.encodek _

/-- Render a checked descriptor to the existing Formula numeric encoding. -/
def renderNumber (n input : ℕ) : Option ℕ :=
  (checked n input).map (fun c => pack (renderCode c))

theorem renderNumber_primrec : Primrec₂ renderNumber :=
  Primrec.option_map checked_primrec ((pack_primrec.comp renderCode_primrec).comp Primrec.snd)

theorem renderNumber_encode {n : ℕ} (p : Yasuhara.Preprocessing.Prenex n) :
    renderNumber n (Encodable.encode p) = some (Encodable.encode p.render) := by
  unfold renderNumber
  rw [checked_encode]
  change some (pack (renderCode (code p))) = _
  rw [renderCode_exact]
  rfl

theorem renamed_render {n m : ℕ} (xs : YasuharaRenaming.MapCode) (f : Fin n → Fin m)
    (h : YasuharaRenaming.Represents xs f) (p : Yasuhara.Preprocessing.Prenex n) :
    (number ((n,m),xs,Encodable.encode p)).bind (renderNumber m) =
      some (Encodable.encode (p.rename f).render) := by
  rw [number_encode xs f h p]
  exact renderNumber_encode _

theorem renderNumber_sound (n input out : ℕ) (h : renderNumber n input = some out) :
    ∃ p : Yasuhara.Preprocessing.Prenex n,Encodable.encode p = input ∧ out = Encodable.encode p.render := by
  cases hc : checked n input with
  | none => simp [renderNumber,hc] at h
  | some c =>
    obtain ⟨p,hp,_⟩ := checked_sound n input c hc
    refine ⟨p,hp,?_⟩
    have he := renderNumber_encode p
    rw [hp] at he
    exact (Option.some.inj (he.symm.trans h)).symm

theorem two_lifts (xs : YasuharaRenaming.MapCode) :
    liftMany 2 xs = 0 :: 1 :: xs.map (fun i => i+2) := by
  change 0 :: List.map Nat.succ (0 :: List.map Nat.succ xs) =
    0 :: 1 :: xs.map (fun i => i+2)
  simp only [List.map_cons,List.map_map]
  rfl

theorem empty_prefix_matrix (n : ℕ) (xs : YasuharaRenaming.MapCode) (ts : TermTokens) :
    renameCode (n,xs) ([],ts) = ([],YasuharaQFRenaming.transform (n,xs) ts) := rfl

theorem alternating_prefix (p : Params) (ts : TermTokens) :
    (renameCode p ([false,true,false],ts)).1 = [false,true,false] := rfl

theorem lifted_permutation : liftMany 2 [1,0] = [0,1,3,2] := rfl

theorem lifted_noninjective : liftMany 2 [0,0] = [0,1,2,2] := rfl

theorem unused_bad_map (input : ℕ) : number ((2,1),[0,1],input) = none := by
  apply number_reject_map
  change YasuharaRenaming.validMap (2,1) [0,1] ≠ true
  decide

theorem impossible_target (input : ℕ) : number ((1,0),[0],input) = none := by
  apply number_reject_map
  change YasuharaRenaming.validMap (1,0) [0] ≠ true
  decide

theorem zero_scope_matrix :
    number ((0,0),[],Encodable.encode (Yasuhara.Preprocessing.Prenex.matrix (QF.top : QF 0))) =
      some (Encodable.encode (Yasuhara.Preprocessing.Prenex.matrix (QF.top : QF 0))) :=
  number_encode [] (fun i => Fin.elim0 i) ⟨rfl,fun i => Fin.elim0 i⟩ (.matrix .top)

theorem capture_regression :
    code ((Yasuhara.Preprocessing.Prenex.ex (.all (.matrix (.atom (.eq (.var 0) (.var 2))))) :
      Yasuhara.Preprocessing.Prenex 1).rename (fun _ => (1 : Fin 2))) =
    code (Yasuhara.Preprocessing.Prenex.ex (.all (.matrix (.atom (.eq (.var 0) (.var 3))))) :
      Yasuhara.Preprocessing.Prenex 2) := rfl

end YuTong.Presburger.ComputabilityFoundation.YasuharaPrenexRenaming
