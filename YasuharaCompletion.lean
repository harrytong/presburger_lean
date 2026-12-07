module

public import YasuharaPrenexRenaming

/-!
Consolidated historical Yasuhara preprocessing and decision integration.
All transformations are compared with the original definitions, not merely
with a semantically equivalent normalizer. Ps derivations and complexity
are deliberately outside this module.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion

abbrev Code := YasuharaPrenexRenaming.Code
abbrev Join := Yasuhara.Preprocessing.Join
abbrev Prenex := Yasuhara.Preprocessing.Prenex

def successorMap (n : ℕ) : List ℕ :=
  Nat.rec [] (fun _ xs => 1 :: xs.map Nat.succ) n

theorem successorMap_primrec : Primrec successorMap := by
  have hm : Primrec (fun xs : List ℕ => xs.map Nat.succ) :=
    Primrec.list_map Primrec.id (Primrec.succ.comp Primrec.snd)
  have hs : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => 1 :: p.2.map Nat.succ) :=
    Primrec.list_cons.comp (Primrec.const 1) (hm.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.nat_rec (Primrec.const ([] : List ℕ)) hs).comp (Primrec.const ()) Primrec.id

theorem successorMap_length (n : ℕ) : (successorMap n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 :: (successorMap n).map Nat.succ).length = n+1
    simp only [List.length_cons,List.length_map,ih]

theorem successorMap_represents (n : ℕ) :
    YasuharaRenaming.Represents (successorMap n) (Fin.succ : Fin n → Fin (n+1)) := by
  refine ⟨successorMap_length n,?_⟩
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change YasuharaEnvironment.lookup (1 :: (successorMap n).map Nat.succ) (j.val+1) = j.val+2
      rw [YasuharaEnvironment.lookup_cons_succ,YasuharaRenaming.lookup_map_of_lt]
      · rw [ih j]; rfl
      · rw [successorMap_length]; exact j.isLt

def shiftQF (n : ℕ) (ts : TermTokens) : TermTokens :=
  YasuharaQFRenaming.transform (n,successorMap n) ts

theorem shiftQF_primrec : Primrec₂ shiftQF :=
  YasuharaQFRenaming.transform_primrec.comp
    (Primrec.fst.pair (successorMap_primrec.comp Primrec.fst)) Primrec.snd

theorem shiftQF_exact {n : ℕ} (q : QF n) :
    shiftQF n (YasuharaUniformBranches.qfCode q) =
      YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF Fin.succ q) :=
  YasuharaQFRenaming.transform_exact _ _ (successorMap_represents n) q

def shiftPrenex (n : ℕ) (c : Code) : Code :=
  YasuharaPrenexRenaming.renameCode (n,successorMap n) c

theorem shiftPrenex_primrec : Primrec₂ shiftPrenex :=
  YasuharaPrenexRenaming.renameCode_primrec.comp
    (Primrec.fst.pair (successorMap_primrec.comp Primrec.fst)) Primrec.snd

theorem shiftPrenex_exact {n : ℕ} (p : Prenex n) :
    shiftPrenex n (YasuharaPrenexRenaming.code p) =
      YasuharaPrenexRenaming.code (p.rename Fin.succ) :=
  YasuharaPrenexRenaming.renameCode_exact _ _ (successorMap_represents n) p

def negateCode (c : Code) : Code := (c.1.map Bool.not,Encoding.Token.neg :: c.2)

theorem negateCode_primrec : Primrec negateCode := by
  have hi : Primrec (fun p : Code × Bool => if p.2 = true then false else true) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const false) (Primrec.const true)
  have hn : Primrec₂ (fun (_ : Code) (b : Bool) => !b) :=
    hi.of_eq (fun p => by cases p.2 <;> rfl)
  exact (Primrec.list_map Primrec.fst hn).pair
    (Primrec.list_cons.comp (Primrec.const Encoding.Token.neg) Primrec.snd)

theorem negateCode_exact : {n : ℕ} → (p : Prenex n) →
    negateCode (YasuharaPrenexRenaming.code p) = YasuharaPrenexRenaming.code p.negate
  | _, .matrix q => rfl
  | _, .ex p => by
    change YasuharaPrenexRenaming.pushCode true (negateCode (YasuharaPrenexRenaming.code p)) = _
    rw [negateCode_exact p]; rfl
  | _, .all p => by
    change YasuharaPrenexRenaming.pushCode false (negateCode (YasuharaPrenexRenaming.code p)) = _
    rw [negateCode_exact p]; rfl

def joinTag : Join → Encoding.Token
  | .conj => .conj
  | .disj => .disj

abbrev MatrixState := ℕ × TermTokens

def matrixTick (s : MatrixState) : MatrixState := (s.1+1,shiftQF s.1 s.2)

theorem matrixTick_primrec : Primrec matrixTick :=
  (Primrec.succ.comp Primrec.fst).pair (shiftQF_primrec.comp Primrec.fst Primrec.snd)

def matrixLoop (fuel : ℕ) (s : MatrixState) : MatrixState :=
  Nat.rec s (fun _ t => matrixTick t) fuel

theorem matrixLoop_primrec : Primrec₂ (fun s fuel => matrixLoop fuel s) := by
  have hs : Primrec₂ (fun (_ : MatrixState) (p : ℕ × MatrixState) => matrixTick p.2) :=
    matrixTick_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem matrixLoop_succ_start (fuel : ℕ) (s : MatrixState) :
    matrixLoop (fuel+1) s = matrixLoop fuel (matrixTick s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change matrixTick (matrixLoop (fuel+1) s) = matrixTick (matrixLoop fuel (matrixTick s))
    rw [ih]

def matrixCombineCode (op : Join) (a : MatrixState) (q : Code) : Code :=
  (q.1,joinTag op :: ((matrixLoop q.1.length a).2 ++ q.2))

theorem matrixCombineCode_primrec (op : Join) : Primrec₂ (matrixCombineCode op) := by
  have hl : Primrec (fun p : MatrixState × Code => matrixLoop p.2.1.length p.1) :=
    matrixLoop_primrec.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  exact (Primrec.fst.comp Primrec.snd).pair
    (Primrec.list_cons.comp (Primrec.const (joinTag op))
      (Primrec.list_append.comp (Primrec.snd.comp hl) (Primrec.snd.comp Primrec.snd)))

theorem matrixCombineCode_push (op : Join) (a : MatrixState) (b : Bool) (q : Code) :
    matrixCombineCode op a (YasuharaPrenexRenaming.pushCode b q) =
      YasuharaPrenexRenaming.pushCode b (matrixCombineCode op (matrixTick a) q) := by
  simp only [matrixCombineCode,YasuharaPrenexRenaming.pushCode,List.length_cons,matrixLoop_succ_start]

theorem matrixCombineCode_exact (op : Join) : {n : ℕ} → (p : QF n) → (q : Prenex n) →
    matrixCombineCode op (n,YasuharaUniformBranches.qfCode p) (YasuharaPrenexRenaming.code q) =
      YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.combineMatrix op p q)
  | _, p, .matrix q => by cases op <;> rfl
  | n, p, .ex q => by
    rw [YasuharaPrenexRenaming.code,matrixCombineCode_push]
    have ht : matrixTick (n,YasuharaUniformBranches.qfCode p) =
        (n+1,YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF Fin.succ p)) := by
      unfold matrixTick; rw [shiftQF_exact]
    rw [ht,matrixCombineCode_exact op _ q]; rfl
  | n, p, .all q => by
    rw [YasuharaPrenexRenaming.code,matrixCombineCode_push]
    have ht : matrixTick (n,YasuharaUniformBranches.qfCode p) =
        (n+1,YasuharaUniformBranches.qfCode (Yasuhara.Preprocessing.renameQF Fin.succ p)) := by
      unfold matrixTick; rw [shiftQF_exact]
    rw [ht,matrixCombineCode_exact op _ q]; rfl

abbrev PrefixState := ℕ × Code

def prefixTick (s : PrefixState) : PrefixState := (s.1+1,shiftPrenex s.1 s.2)

theorem prefixTick_primrec : Primrec prefixTick :=
  (Primrec.succ.comp Primrec.fst).pair (shiftPrenex_primrec.comp Primrec.fst Primrec.snd)

def prefixLoop (fuel : ℕ) (s : PrefixState) : PrefixState :=
  Nat.rec s (fun _ t => prefixTick t) fuel

theorem prefixLoop_primrec : Primrec₂ (fun s fuel => prefixLoop fuel s) := by
  have hs : Primrec₂ (fun (_ : PrefixState) (p : ℕ × PrefixState) => prefixTick p.2) :=
    prefixTick_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

theorem prefixLoop_succ_start (fuel : ℕ) (s : PrefixState) :
    prefixLoop (fuel+1) s = prefixLoop fuel (prefixTick s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change prefixTick (prefixLoop (fuel+1) s) = prefixTick (prefixLoop fuel (prefixTick s))
    rw [ih]

def attach (bs : List Bool) (c : Code) : Code := (bs ++ c.1,c.2)

theorem attach_primrec : Primrec₂ attach :=
  (Primrec.list_append.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.snd.comp Primrec.snd)

def combineCode (op : Join) (a : PrefixState) (q : Code) : Code :=
  let r := prefixLoop a.2.1.length (a.1,q)
  attach a.2.1 (matrixCombineCode op (r.1,a.2.2) r.2)

theorem combineCode_primrec (op : Join) : Primrec₂ (combineCode op) := by
  have hr : Primrec (fun p : PrefixState × Code => prefixLoop p.1.2.1.length (p.1.1,p.2)) :=
    prefixLoop_primrec.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  exact attach_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    ((matrixCombineCode_primrec op).comp
      ((Primrec.fst.comp hr).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (Primrec.snd.comp hr))

theorem combineCode_push (op : Join) (n : ℕ) (b : Bool) (p q : Code) :
    combineCode op (n,YasuharaPrenexRenaming.pushCode b p) q =
      YasuharaPrenexRenaming.pushCode b (combineCode op (n+1,p) (shiftPrenex n q)) := by
  simp only [combineCode,YasuharaPrenexRenaming.pushCode,List.length_cons,
    prefixLoop_succ_start,prefixTick,attach,List.cons_append]

theorem combineCode_exact (op : Join) : {n : ℕ} → (p q : Prenex n) →
    combineCode op (n,YasuharaPrenexRenaming.code p) (YasuharaPrenexRenaming.code q) =
      YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.combine op p q)
  | n, .matrix p, q => by
    change matrixCombineCode op (n,YasuharaUniformBranches.qfCode p) (YasuharaPrenexRenaming.code q) = _
    exact matrixCombineCode_exact op p q
  | n, .ex p, q => by
    rw [YasuharaPrenexRenaming.code,combineCode_push,shiftPrenex_exact,combineCode_exact op]
    rfl
  | n, .all p, q => by
    rw [YasuharaPrenexRenaming.code,combineCode_push,shiftPrenex_exact,combineCode_exact op]
    rfl

theorem negate_primrec (n : ℕ) : Primrec (@Yasuhara.Preprocessing.Prenex.negate n) := by
  apply Primrec.encode_iff.mp
  exact Primrec.of_eq (Primrec.encode.comp (negateCode_primrec.comp (YasuharaPrenexRenaming.code_primrec n)))
    (fun p => by rw [negateCode_exact,YasuharaPrenexRenaming.code_encode])

theorem combine_primrec (n : ℕ) (op : Join) : Primrec₂ (@Yasuhara.Preprocessing.combine op n) := by
  change Primrec (fun p : Prenex n × Prenex n => Yasuhara.Preprocessing.combine op p.1 p.2)
  apply Primrec.encode_iff.mp
  have hp : Primrec (fun p : Prenex n × Prenex n => (n,YasuharaPrenexRenaming.code p.1)) :=
    (Primrec.const n).pair ((YasuharaPrenexRenaming.code_primrec n).comp Primrec.fst)
  exact Primrec.of_eq (Primrec.encode.comp ((combineCode_primrec op).comp hp
    ((YasuharaPrenexRenaming.code_primrec n).comp Primrec.snd)))
    (fun p => by rw [combineCode_exact,YasuharaPrenexRenaming.code_encode])

/-- Exact historical implication and biconditional expansion. -/
def binaryData (op : Yasuhara.Iteration.Binary) (n : ℕ) (p q : Code) : Code :=
  match op with
  | .conj => combineCode .conj (n,p) q
  | .disj => combineCode .disj (n,p) q
  | .imp => combineCode .disj (n,negateCode p) q
  | .iff => combineCode .conj
      (n,combineCode .disj (n,negateCode p) q)
      (combineCode .disj (n,negateCode q) p)

theorem binaryData_primrec (op : Yasuhara.Iteration.Binary) :
    Primrec (fun p : ℕ × Code × Code => binaryData op p.1 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ℕ × Code × Code => p.1) := Primrec.fst
  have hp : Primrec (fun p : ℕ × Code × Code => p.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun p : ℕ × Code × Code => p.2.2) := Primrec.snd.comp Primrec.snd
  cases op with
  | conj => exact (combineCode_primrec .conj).comp (hn.pair hp) hq
  | disj => exact (combineCode_primrec .disj).comp (hn.pair hp) hq
  | imp => exact (combineCode_primrec .disj).comp (hn.pair (negateCode_primrec.comp hp)) hq
  | iff =>
    exact (combineCode_primrec .conj).comp
      (hn.pair ((combineCode_primrec .disj).comp (hn.pair (negateCode_primrec.comp hp)) hq))
      ((combineCode_primrec .disj).comp (hn.pair (negateCode_primrec.comp hq)) hp)

theorem binaryData_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (p q : Formula n) :
    binaryData op n (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex p))
      (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex q)) =
    YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex (op.formula p q)) := by
  cases op <;> simp only [binaryData,negateCode_exact,combineCode_exact]
  all_goals rfl

abbrev Output := Option Code
abbrev Key := ℕ × TermTokens
abbrev Recursor := Key → Output
abbrev PairData := YasuharaUniformTraversal.PairData
abbrev Row := List (TermTokens × Output)
abbrev Table := List (ℕ × Row)

def binaryScan (op : Yasuhara.Iteration.Binary) (rec : Recursor) (n : ℕ) (xs : TermTokens) : Output :=
  (YasuharaUniformTraversal.readPair n xs).bind (fun fields =>
    (rec (n,xs)).bind (fun p => (rec (n,fields.2.2)).map (binaryData op n p)))

theorem binaryScan_parameterized_primrec {α : Type} [Primcodable α]
    (op : Yasuhara.Iteration.Binary) (scope : α → ℕ) (rec : α → Key → Output)
    (hn : Primrec scope) (hr : Primrec₂ rec) :
    Primrec₂ (fun a xs => binaryScan op (rec a) (scope a) xs) := by
  have hb : Primrec₂ (fun (a : α × TermTokens) (fields : PairData) =>
      (rec a.1 (scope a.1,a.2)).bind (fun p =>
        (rec a.1 (scope a.1,fields.2.2)).map (binaryData op (scope a.1) p))) := by
    have hl : Primrec (fun a : (α × TermTokens) × PairData => rec a.1.1 (scope a.1.1,a.1.2)) :=
      hr.comp (Primrec.fst.comp Primrec.fst)
        ((hn.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
    have hm : Primrec₂ (fun (a : (α × TermTokens) × PairData) (p : Code) =>
        (rec a.1.1 (scope a.1.1,a.2.2.2)).map (binaryData op (scope a.1.1) p)) := by
      have hright : Primrec (fun a : ((α × TermTokens) × PairData) × Code =>
          rec a.1.1.1 (scope a.1.1.1,a.1.2.2.2)) :=
        hr.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          ((hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      have hv : Primrec₂ (fun (a : ((α × TermTokens) × PairData) × Code) (q : Code) =>
          binaryData op (scope a.1.1.1) a.2 q) :=
        (binaryData_primrec op).comp
          ((hn.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
      exact Primrec.option_map hright hv
    exact Primrec.option_bind hl hm
  exact Primrec.option_bind
    (YasuharaUniformTraversal.readPair_primrec.comp (hn.comp Primrec.fst) Primrec.snd) hb

def leaf (n : ℕ) (xs : TermTokens) : Output :=
  (parseCoreFromInput n xs).bind (fun p =>
    (YasuharaUniformBranches.validateQF n p.1).map (fun ts => ([],ts)))

theorem leaf_primrec : Primrec₂ leaf := by
  have hm : Primrec (fun ts : TermTokens => (([] : List Bool),ts)) := (Primrec.const []).pair Primrec.id
  have hs : Primrec₂ (fun (a : ℕ × TermTokens) (p : TermTokenPair) =>
      (YasuharaUniformBranches.validateQF a.1 p.1).map (fun ts => (([] : List Bool),ts))) :=
    (Primrec.option_map₁ hm).comp
      (YasuharaUniformBranches.validateQF_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact Primrec.option_bind parseCoreFromInput_primrec hs

theorem pushCode_primrec (b : Bool) : Primrec (YasuharaPrenexRenaming.pushCode b) :=
  (Primrec.list_cons.comp (Primrec.const b) Primrec.fst).pair Primrec.snd

def headStep (n : ℕ) (rec : Recursor) (p : Encoding.Token × TermTokens) : Output :=
  if p.1 = .neg then (rec (n,p.2)).map negateCode
  else if p.1 = .conj then binaryScan .conj rec n p.2
  else if p.1 = .disj then binaryScan .disj rec n p.2
  else if p.1 = .imp then binaryScan .imp rec n p.2
  else if p.1 = .iff then binaryScan .iff rec n p.2
  else if p.1 = .ex then (rec (n+1,p.2)).map (YasuharaPrenexRenaming.pushCode false)
  else if p.1 = .all then (rec (n+1,p.2)).map (YasuharaPrenexRenaming.pushCode true)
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
  have he := (Primrec.option_map₁ (pushCode_primrec false)).comp next
  have ha := (Primrec.option_map₁ (pushCode_primrec true)).comp next
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.neg))
    ((Primrec.option_map₁ negateCode_primrec).comp same) (Primrec.ite (Primrec.eq.comp ht (Primrec.const Encoding.Token.conj))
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
  cases hp : YasuharaUniformTraversal.readPair n xs with
  | none => rfl
  | some p =>
    have hm := h p.2.2 (tokenSuffix_trans (YasuharaUniformTraversal.readPair_suffix n xs p hp) hx)
    change (f (n,xs)).bind (fun a => (f (n,p.2.2)).map (binaryData op n a)) =
      (g (n,xs)).bind (fun a => (g (n,p.2.2)).map (binaryData op n a))
    rw [h xs hx,hm]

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
      some ([],YasuharaUniformBranches.qfCode q) := by
  unfold leaf
  rw [parseCoreFromInput_encode]
  change (YasuharaUniformBranches.validateQF n (CoreTranslation.encodeCore (qfToCore q))).map _ = _
  rw [YasuharaUniformBranches.validateQF_restore,YasuharaUniformNormalization.scopeQFDecode_encode]
  rfl

theorem step_binary {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (p q : Formula n) (rest : TermTokens) :
    step n rec (CoreTranslation.encodeCore (op.formula p q) ++ rest) =
      binaryScan op rec n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) := by
  cases op <;> simp [step,headStep,Yasuhara.Iteration.Binary.formula,CoreTranslation.encodeCore,List.append_assoc]

theorem binaryScan_exact {n : ℕ} (op : Yasuhara.Iteration.Binary) (rec : Recursor)
    (p q : Formula n) (rest : TermTokens)
    (hp : rec (n,CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) =
      some (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex p)))
    (hq : rec (n,CoreTranslation.encodeCore q ++ rest) =
      some (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex q))) :
    binaryScan op rec n (CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest)) =
      some (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex (op.formula p q))) := by
  unfold binaryScan
  rw [YasuharaUniformTraversal.readPair_encode]
  change (rec (n,CoreTranslation.encodeCore p ++ (CoreTranslation.encodeCore q ++ rest))).bind
    (fun a => (rec (n,CoreTranslation.encodeCore q ++ rest)).map (binaryData op n a)) = _
  rw [hp]
  change (rec (n,CoreTranslation.encodeCore q ++ rest)).map
    (binaryData op n (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex p))) = _
  rw [hq]
  change some (binaryData op n (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex p))
    (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex q))) = _
  rw [binaryData_exact]

theorem approx_encode (fuel : ℕ) {n : ℕ} (f : Formula n) (rest : TermTokens)
    (hf : CoreTranslation.coreSize f ≤ fuel) :
    approx fuel n (CoreTranslation.encodeCore f ++ rest) =
      some (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex f)) := by
  induction fuel generalizing n f rest with
  | zero => have hp := YasuharaBoundedTraversal.coreSize_positive f; omega
  | succ fuel ih =>
    cases f with
    | atom a =>
      cases a with
      | eq s t => exact leaf_encode (.atom (.eq s t)) rest
      | lt s t => exact leaf_encode (.atom (.lt s t)) rest
      | cong k hk s t => exact leaf_encode (.atom (.cong k hk s t)) rest
    | top => exact leaf_encode (QF.top : QF n) rest
    | bot => exact leaf_encode (QF.bot : QF n) rest
    | neg p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (approx fuel n (CoreTranslation.encodeCore p ++ rest)).map negateCode = _
      rw [ih p rest hp]
      change some (negateCode (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex p))) = _
      rw [negateCode_exact]; rfl
    | conj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact (step_binary .conj (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .conj (fun key : Key => approx fuel key.1 key.2) p q rest (ih p _ hp) (ih q rest hq))
    | disj p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact (step_binary .disj (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .disj (fun key : Key => approx fuel key.1 key.2) p q rest (ih p _ hp) (ih q rest hq))
    | imp p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact (step_binary .imp (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .imp (fun key : Key => approx fuel key.1 key.2) p q rest (ih p _ hp) (ih q rest hq))
    | iff p q =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      have hq : CoreTranslation.coreSize q ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      exact (step_binary .iff (fun key : Key => approx fuel key.1 key.2) p q rest).trans
        (binaryScan_exact .iff (fun key : Key => approx fuel key.1 key.2) p q rest (ih p _ hp) (ih q rest hq))
    | ex p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (approx fuel (n+1) (CoreTranslation.encodeCore p ++ rest)).map (YasuharaPrenexRenaming.pushCode false) = _
      rw [ih p rest hp]; rfl
    | all p =>
      have hp : CoreTranslation.coreSize p ≤ fuel := by simp only [CoreTranslation.coreSize] at hf; omega
      change (approx fuel (n+1) (CoreTranslation.encodeCore p ++ rest)).map (YasuharaPrenexRenaming.pushCode true) = _
      rw [ih p rest hp]; rfl

/-- Full syntax validation and sufficient input-derived fuel. -/
def convertTokens (n : ℕ) (xs : TermTokens) : Output :=
  (YasuharaUniformBranches.validateFormula n xs).bind (fun _ => approx xs.length n xs)

theorem convertTokens_primrec : Primrec₂ convertTokens :=
  Primrec.option_bind YasuharaUniformBranches.validateFormula_primrec
    (approx_primrec.comp
      ((Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.fst))

theorem convertTokens_encode {n : ℕ} (f : Formula n) :
    convertTokens n (CoreTranslation.encodeCore f) =
      some (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex f)) := by
  unfold convertTokens
  rw [YasuharaUniformBranches.validateFormula_restore,CoreTranslation.decodeCore_encode]
  change approx (CoreTranslation.encodeCore f).length n (CoreTranslation.encodeCore f) = _
  simpa only [List.append_nil] using approx_encode _ f [] (CoreTranslation.coreSize_le_length f)

theorem convertTokens_spec (n : ℕ) (xs : TermTokens) :
    convertTokens n xs = (CoreTranslation.decodeCore n xs).map
      (fun f => YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex f)) := by
  cases hd : CoreTranslation.decodeCore n xs with
  | none => simp [convertTokens,YasuharaUniformBranches.validateFormula_restore,hd]
  | some f =>
    have he := CoreTranslation.decodeCore_sound n xs f hd
    subst xs
    simpa only [Option.map_some] using convertTokens_encode f

def prenexNumber (n input : ℕ) : Option ℕ :=
  (YasuharaUniformNormalization.canonicalTokens input).bind
    (fun xs => (convertTokens n xs).map Encodable.encode)

theorem prenexNumber_primrec : Primrec₂ prenexNumber :=
  Primrec.option_bind (YasuharaUniformNormalization.canonicalTokens_primrec.comp Primrec.snd)
    ((Primrec.option_map₁ Primrec.encode).comp
      (convertTokens_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem prenexNumber_encode {n : ℕ} (f : Formula n) :
    prenexNumber n (Encodable.encode f) = some (Encodable.encode (Yasuhara.Preprocessing.prenex f)) := by
  rw [CoreTranslation.core_encode_eq]
  unfold prenexNumber
  rw [YasuharaUniformNormalization.canonicalTokens_pack]
  change (convertTokens n (CoreTranslation.encodeCore f)).map Encodable.encode = _
  rw [convertTokens_encode]
  exact congrArg some (YasuharaPrenexRenaming.code_encode _)

theorem prenexNumber_sound (n input out : ℕ) (h : prenexNumber n input = some out) :
    ∃ f : Formula n,Encodable.encode f = input ∧ out = Encodable.encode (Yasuhara.Preprocessing.prenex f) := by
  unfold prenexNumber at h
  cases hx : YasuharaUniformNormalization.canonicalTokens input with
  | none => simp [hx] at h
  | some xs =>
    simp only [hx,Option.bind] at h
    change (convertTokens n xs).map Encodable.encode = some out at h
    rw [convertTokens_spec] at h
    cases hd : CoreTranslation.decodeCore n xs with
    | none => simp [hd] at h
    | some f =>
      refine ⟨f,?_,?_⟩
      · rw [CoreTranslation.core_encode_eq,CoreTranslation.decodeCore_sound n xs f hd]
        exact YasuharaUniformNormalization.canonicalTokens_sound input xs hx
      · simpa [hd,YasuharaPrenexRenaming.code_encode] using h.symm

theorem prenexNumber_accepts_iff (n input : ℕ) :
    (∃ out,prenexNumber n input = some out) ↔ ∃ f : Formula n,Encodable.encode f = input := by
  constructor
  · rintro ⟨out,h⟩; obtain ⟨f,hf,_⟩ := prenexNumber_sound n input out h; exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,prenexNumber_encode f⟩

theorem prenexNumber_decode {n : ℕ} (f : Formula n) :
    (prenexNumber n (Encodable.encode f)).bind (Encodable.decode (α := Prenex n)) =
      some (Yasuhara.Preprocessing.prenex f) := by
  rw [prenexNumber_encode]; exact Encodable.encodek _

def recoverPrenex (n : ℕ) (o : Option ℕ) : Prenex n :=
  (o.bind Encodable.decode).getD (.matrix .bot)

theorem recoverPrenex_primrec (n : ℕ) : Primrec (recoverPrenex n) := by
  have hd : Primrec (fun o : Option ℕ => o.bind (Encodable.decode (α := Prenex n))) :=
    Primrec.option_bind Primrec.id (Primrec.decode.comp Primrec.snd)
  have hs : Primrec₂ (fun (_ : Option ℕ) (p : Prenex n) => p) := Primrec.snd
  exact (Primrec.option_casesOn hd (Primrec.const (Yasuhara.Preprocessing.Prenex.matrix QF.bot : Prenex n)) hs).of_eq
    (fun o => by unfold recoverPrenex; cases o.bind (Encodable.decode (α := Prenex n)) <;> rfl)

theorem prenex_primrec (n : ℕ) : Primrec (@Yasuhara.Preprocessing.prenex n) := by
  have hp : Primrec (fun f : Formula n => recoverPrenex n (prenexNumber n (Encodable.encode f))) :=
    (recoverPrenex_primrec n).comp (prenexNumber_primrec.comp (Primrec.const n) Primrec.encode)
  exact hp.of_eq (fun f => by unfold recoverPrenex; rw [prenexNumber_decode]; rfl)

theorem prenexNumber_semantics {n : ℕ} (f : Formula n) (ρ : Env n) :
    (Yasuhara.Preprocessing.prenex f).render.eval ρ ↔ f.eval ρ :=
  (Yasuhara.Preprocessing.Prenex.render_correct _ ρ).trans (Yasuhara.Preprocessing.prenex_correct f ρ)

/-- Existential descriptors: false is an existential binder; true is negation. -/
abbrev ENCode := List Bool × YasuharaUniformLiterals.DNFCode
abbrev ENPair := ENCode × ENCode

def enPush (b : Bool) (c : ENCode) : ENCode := (b :: c.1,c.2)

def enCode : {n : ℕ} → Yasuhara.Preprocessing.ExistentialForm n → ENCode
  | _, .matrix d => ([],YasuharaUniformLiterals.dnfCode d)
  | _, .ex p => enPush false (enCode p)
  | _, .neg p => enPush true (enCode p)

theorem enPush_primrec (b : Bool) : Primrec (enPush b) :=
  (Primrec.list_cons.comp (Primrec.const b) Primrec.fst).pair Primrec.snd

/-- Carry both polarities while folding the ordered original binder list. -/
def enTick (b : Bool) (r : ENPair) : ENPair :=
  if b then (enPush true (enPush false r.2),enPush false r.2)
  else (enPush false r.1,enPush true (enPush false r.1))

theorem enTick_primrec : Primrec₂ enTick := by
  have hp : Primrec (fun p : Bool × ENPair => enPush false p.2.1) :=
    (enPush_primrec false).comp (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun p : Bool × ENPair => enPush false p.2.2) :=
    (enPush_primrec false).comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (((enPush_primrec true).comp hq).pair hq)
    (hp.pair ((enPush_primrec true).comp hp))

def enFold (bs : List Bool) (r : ENPair) : ENPair := bs.foldr enTick r

theorem enFold_primrec : Primrec₂ enFold := by
  have hs : Primrec₂ (fun (_ : List Bool × ENPair) (p : Bool × ENPair) => enTick p.1 p.2) :=
    enTick_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst Primrec.snd hs

def matrixPair (n : ℕ) (ts : TermTokens) : ENPair :=
  let d := YasuharaUniformNormalization.dnfApprox n ts.length ts
  (([],d.1),([],d.2))

theorem matrixPair_primrec : Primrec₂ matrixPair := by
  have hd := YasuharaUniformNormalization.dnfApprox_primrec.comp
    ((Primrec.list_length.comp Primrec.snd).pair Primrec.id)
  exact ((Primrec.const ([] : List Bool)).pair (Primrec.fst.comp hd)).pair
    ((Primrec.const ([] : List Bool)).pair (Primrec.snd.comp hd))

def existentialPair (n : ℕ) (c : Code) : ENPair :=
  enFold c.1 (matrixPair (n+c.1.length) c.2)

theorem existentialPair_primrec : Primrec₂ existentialPair :=
  enFold_primrec.comp (Primrec.fst.comp Primrec.snd)
    (matrixPair_primrec.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))

theorem existentialPair_push (n : ℕ) (b : Bool) (c : Code) :
    existentialPair n (YasuharaPrenexRenaming.pushCode b c) = enTick b (existentialPair (n+1) c) := by
  have he : n+(c.1.length+1) = (n+1)+c.1.length := by omega
  simp only [existentialPair,YasuharaPrenexRenaming.pushCode,List.length_cons,he,enFold,List.foldr_cons]

theorem existentialPair_exact : {n : ℕ} → (p : Prenex n) →
    existentialPair n (YasuharaPrenexRenaming.code p) =
      (enCode (Yasuhara.Preprocessing.toExistential p false),enCode (Yasuhara.Preprocessing.toExistential p true))
  | n, .matrix q => by
    have hd := YasuharaUniformNormalization.dnfApprox_encode n
      (CoreTranslation.encodeCore (qfToCore q)).length q [] (CoreTranslation.coreSize_le_length _)
    simp only [List.append_nil] at hd
    change (([],(YasuharaUniformNormalization.dnfApprox n
        (CoreTranslation.encodeCore (qfToCore q)).length (CoreTranslation.encodeCore (qfToCore q))).1),
      ([],(YasuharaUniformNormalization.dnfApprox n
        (CoreTranslation.encodeCore (qfToCore q)).length (CoreTranslation.encodeCore (qfToCore q))).2)) = _
    rw [hd]; rfl
  | n, .ex p => by
    rw [YasuharaPrenexRenaming.code,existentialPair_push,existentialPair_exact p]; rfl
  | n, .all p => by
    rw [YasuharaPrenexRenaming.code,existentialPair_push,existentialPair_exact p]; rfl

def selectEN (b : Bool) (p : ENPair) : ENCode := if b then p.2 else p.1

theorem selectEN_primrec : Primrec₂ selectEN :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)

def existentialCode (n : ℕ) (c : Code) (b : Bool) : ENCode := selectEN b (existentialPair n c)

theorem existentialCode_primrec : Primrec (fun p : ℕ × Code × Bool => existentialCode p.1 p.2.1 p.2.2) :=
  selectEN_primrec.comp (Primrec.snd.comp Primrec.snd)
    (existentialPair_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))

theorem existentialCode_exact {n : ℕ} (p : Prenex n) (b : Bool) :
    existentialCode n (YasuharaPrenexRenaming.code p) b = enCode (Yasuhara.Preprocessing.toExistential p b) := by
  unfold existentialCode
  rw [existentialPair_exact]
  cases b <;> rfl

/-- Exact code of the proof-independent structural existential form. -/
theorem toExistential_code_primrec (n : ℕ) :
    Primrec₂ (fun (p : Prenex n) b => enCode (Yasuhara.Preprocessing.toExistential p b)) := by
  have h := existentialCode_primrec.comp
    ((Primrec.const n).pair (((YasuharaPrenexRenaming.code_primrec n).comp Primrec.fst).pair Primrec.snd))
  exact h.of_eq (fun p => existentialCode_exact p.1 p.2)

def enRender (c : ENCode) : TermTokens :=
  c.1.foldr (fun b ts => (if b then Encoding.Token.neg else Encoding.Token.ex) :: ts)
    (YasuharaUniformStep8.dnfTokens c.2)

theorem enRender_primrec : Primrec enRender := by
  have hs : Primrec₂ (fun (_ : ENCode) (p : Bool × TermTokens) =>
      (if p.1 then Encoding.Token.neg else Encoding.Token.ex) :: p.2) :=
    Primrec.list_cons.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const Encoding.Token.neg) (Primrec.const Encoding.Token.ex)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (YasuharaUniformStep8.dnfTokens_primrec.comp Primrec.snd) hs

theorem dnfTokens_exact {n : ℕ} (d : Yasuhara.DNF n) :
    YasuharaUniformStep8.dnfTokens (YasuharaUniformLiterals.dnfCode d) =
      CoreTranslation.encodeCore (Yasuhara.Step9.render d) := by
  have h := YasuharaUniformStep9.dnfTokens_formula_encode d
  rw [CoreTranslation.core_encode_eq] at h
  exact pack_injective h

theorem enRender_exact : {n : ℕ} → (p : Yasuhara.Preprocessing.ExistentialForm n) →
    enRender (enCode p) = CoreTranslation.encodeCore p.render
  | _, .matrix d => dnfTokens_exact d
  | _, .ex p => by
    change Encoding.Token.ex :: enRender (enCode p) = Encoding.Token.ex :: CoreTranslation.encodeCore p.render
    rw [enRender_exact p]
  | _, .neg p => by
    change Encoding.Token.neg :: enRender (enCode p) = Encoding.Token.neg :: CoreTranslation.encodeCore p.render
    rw [enRender_exact p]

/-- Validated Prenex input, exact structural output (not only its rendering). -/
def existentialNumber (n : ℕ) (input : ℕ × Bool) : Option ℕ :=
  (YasuharaPrenexRenaming.checked n input.1).map (fun c => Encodable.encode (existentialCode n c input.2))

theorem existentialNumber_primrec : Primrec₂ existentialNumber := by
  have hs : Primrec₂ (fun (p : ℕ × (ℕ × Bool)) (c : Code) => Encodable.encode (existentialCode p.1 c p.2.2)) :=
    Primrec.encode.comp (existentialCode_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  exact Primrec.option_map
    (YasuharaPrenexRenaming.checked_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) hs

theorem existentialNumber_encode {n : ℕ} (p : Prenex n) (b : Bool) :
    existentialNumber n (Encodable.encode p,b) =
      some (Encodable.encode (enCode (Yasuhara.Preprocessing.toExistential p b))) := by
  unfold existentialNumber
  rw [YasuharaPrenexRenaming.checked_encode]
  change some (Encodable.encode (existentialCode n (YasuharaPrenexRenaming.code p) b)) = _
  rw [existentialCode_exact]

theorem existentialNumber_sound (n input out : ℕ) (b : Bool)
    (h : existentialNumber n (input,b) = some out) :
    ∃ p : Prenex n,Encodable.encode p = input ∧
      out = Encodable.encode (enCode (Yasuhara.Preprocessing.toExistential p b)) := by
  cases hc : YasuharaPrenexRenaming.checked n input with
  | none => simp [existentialNumber,hc] at h
  | some c =>
    obtain ⟨p,hp,_⟩ := YasuharaPrenexRenaming.checked_sound n input c hc
    refine ⟨p,hp,?_⟩
    have he := existentialNumber_encode p b
    rw [hp] at he
    exact (Option.some.inj (he.symm.trans h)).symm

/-- Complete historical preprocessing, with the actual intermediate Prenex. -/
def preprocessNumber (n input : ℕ) : Option ℕ :=
  (prenexNumber n input).bind (fun k =>
    (YasuharaPrenexRenaming.checked n k).map (fun c => pack (enRender (existentialCode n c false))))

theorem preprocessNumber_primrec : Primrec₂ preprocessNumber := by
  have hr : Primrec₂ (fun (p : ℕ × ℕ) (c : Code) => pack (enRender (existentialCode p.1 c false))) :=
    pack_primrec.comp (enRender_primrec.comp (existentialCode_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.const false)))))
  have hs : Primrec₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
      (YasuharaPrenexRenaming.checked p.1 k).map (fun c => pack (enRender (existentialCode p.1 c false)))) :=
    Primrec.option_map (YasuharaPrenexRenaming.checked_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.option_bind prenexNumber_primrec hs

theorem preprocessNumber_encode {n : ℕ} (f : Formula n) :
    preprocessNumber n (Encodable.encode f) = some (Encodable.encode (Yasuhara.Preprocessing.preprocess f)) := by
  unfold preprocessNumber
  rw [prenexNumber_encode]
  change (YasuharaPrenexRenaming.checked n (Encodable.encode (Yasuhara.Preprocessing.prenex f))).map
    (fun c => pack (enRender (existentialCode n c false))) = _
  rw [YasuharaPrenexRenaming.checked_encode]
  change some (pack (enRender (existentialCode n
    (YasuharaPrenexRenaming.code (Yasuhara.Preprocessing.prenex f)) false))) = _
  rw [existentialCode_exact,enRender_exact]
  rfl

theorem preprocessNumber_sound (n input out : ℕ) (h : preprocessNumber n input = some out) :
    ∃ f : Formula n,Encodable.encode f = input ∧ out = Encodable.encode (Yasuhara.Preprocessing.preprocess f) := by
  cases hp : prenexNumber n input with
  | none => simp [preprocessNumber,hp] at h
  | some p =>
    obtain ⟨f,hf,_⟩ := prenexNumber_sound n input p hp
    refine ⟨f,hf,?_⟩
    have he := preprocessNumber_encode f
    rw [hf] at he
    exact (Option.some.inj (he.symm.trans h)).symm

theorem preprocessNumber_accepts_iff (n input : ℕ) :
    (∃ out,preprocessNumber n input = some out) ↔ ∃ f : Formula n,Encodable.encode f = input := by
  constructor
  · rintro ⟨out,h⟩; obtain ⟨f,hf,_⟩ := preprocessNumber_sound n input out h; exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,preprocessNumber_encode f⟩

theorem preprocessNumber_decode {n : ℕ} (f : Formula n) :
    (preprocessNumber n (Encodable.encode f)).bind (Encodable.decode (α := Formula n)) =
      some (Yasuhara.Preprocessing.preprocess f) := by
  rw [preprocessNumber_encode]; exact Encodable.encodek _

def recoverFormula (n : ℕ) (o : Option ℕ) : Formula n :=
  (o.bind Encodable.decode).getD .bot

theorem recoverFormula_primrec (n : ℕ) : Primrec (recoverFormula n) := by
  have hd : Primrec (fun o : Option ℕ => o.bind (Encodable.decode (α := Formula n))) :=
    Primrec.option_bind Primrec.id (Primrec.decode.comp Primrec.snd)
  have hs : Primrec₂ (fun (_ : Option ℕ) (f : Formula n) => f) := Primrec.snd
  exact (Primrec.option_casesOn hd (Primrec.const (Formula.bot : Formula n)) hs).of_eq
    (fun o => by unfold recoverFormula; cases o.bind (Encodable.decode (α := Formula n)) <;> rfl)

theorem preprocess_primrec (n : ℕ) : Primrec (@Yasuhara.Preprocessing.preprocess n) := by
  have hp : Primrec (fun f : Formula n => recoverFormula n (preprocessNumber n (Encodable.encode f))) :=
    (recoverFormula_primrec n).comp (preprocessNumber_primrec.comp (Primrec.const n) Primrec.encode)
  exact hp.of_eq (fun f => by unfold recoverFormula; rw [preprocessNumber_decode]; rfl)

theorem preprocess_computable (n : ℕ) : Computable (@Yasuhara.Preprocessing.preprocess n) :=
  (preprocess_primrec n).to_comp

theorem existentialNormalForm_code_primrec (n : ℕ) :
    Primrec (fun f : Formula n => enCode (Yasuhara.Preprocessing.existentialNormalForm f)) :=
  (toExistential_code_primrec n).comp (prenex_primrec n) (Primrec.const false)

def eliminateNumber (n input : ℕ) : Option ℕ :=
  (preprocessNumber n input).bind (YasuharaUniformFinish.finishNumber n)

theorem eliminateNumber_primrec : Primrec₂ eliminateNumber :=
  Primrec.option_bind preprocessNumber_primrec
    (YasuharaUniformFinish.finishNumber_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem eliminateNumber_encode {n : ℕ} (f : Formula n) :
    eliminateNumber n (Encodable.encode f) = some (Encodable.encode (Yasuhara.Preprocessing.eliminate f)) := by
  unfold eliminateNumber
  rw [preprocessNumber_encode]
  exact YasuharaUniformFinish.finishNumber_encode _

theorem eliminateNumber_sound (n input out : ℕ) (h : eliminateNumber n input = some out) :
    ∃ f : Formula n,Encodable.encode f = input ∧ out = Encodable.encode (Yasuhara.Preprocessing.eliminate f) := by
  cases hp : preprocessNumber n input with
  | none => simp [eliminateNumber,hp] at h
  | some p =>
    obtain ⟨f,hf,_⟩ := preprocessNumber_sound n input p hp
    refine ⟨f,hf,?_⟩
    have he := eliminateNumber_encode f
    rw [hf] at he
    exact (Option.some.inj (he.symm.trans h)).symm

theorem eliminateNumber_decode {n : ℕ} (f : Formula n) :
    (eliminateNumber n (Encodable.encode f)).bind (Encodable.decode (α := QF n)) =
      some (Yasuhara.Preprocessing.eliminate f) := by
  rw [eliminateNumber_encode]; exact Encodable.encodek _

theorem eliminate_primrec (n : ℕ) : Primrec (@Yasuhara.Preprocessing.eliminate n) :=
  (YasuharaUniformFinish.eliminate_primrec n).comp (preprocess_primrec n)

theorem eliminateNumber_accepts_iff (n input : ℕ) :
    (∃ out,eliminateNumber n input = some out) ↔ ∃ f : Formula n,Encodable.encode f = input := by
  constructor
  · rintro ⟨out,h⟩; obtain ⟨f,hf,_⟩ := eliminateNumber_sound n input out h; exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩; exact ⟨_,eliminateNumber_encode f⟩

theorem eliminateNumber_semantics (n input out : ℕ) (h : eliminateNumber n input = some out) (ρ : Env n) :
    ∃ f : Formula n,∃ q : QF n,Encodable.encode f = input ∧ Encodable.decode out = some q ∧ (q.eval ρ ↔ f.eval ρ) := by
  obtain ⟨f,hf,ho⟩ := eliminateNumber_sound n input out h
  refine ⟨f,Yasuhara.Preprocessing.eliminate f,hf,?_,Yasuhara.Preprocessing.eliminate_correct f ρ⟩
  rw [ho]; exact Encodable.encodek _

theorem preprocessNumber_reject (n input : ℕ) (h : Encodable.decode (α := Formula n) input = none) :
    preprocessNumber n input = none := by
  cases hp : preprocessNumber n input with
  | none => rfl
  | some out =>
    obtain ⟨f,hf,_⟩ := preprocessNumber_sound n input out hp
    rw [← hf,Encodable.encodek] at h; cases h

theorem eliminateNumber_reject (n input : ℕ) (h : Encodable.decode (α := Formula n) input = none) :
    eliminateNumber n input = none := by simp [eliminateNumber,preprocessNumber_reject n input h]

theorem complete_pipeline (n input : ℕ) : eliminateNumber n input =
    (preprocessNumber n input).bind (YasuharaUniformFinish.finishNumber n) := rfl

theorem historical_pass_count {n : ℕ} (f : Formula n) :
    Yasuhara.Iteration.passCount (Yasuhara.Preprocessing.preprocess f) =
      (Yasuhara.Preprocessing.prenex f).binders :=
  Yasuhara.Preprocessing.elimination_passes f

/-- Historical preprocessing precedes the existing represented-environment checker. -/
def environmentNumber (p : YasuharaEnvironment.Input) : Option Bool :=
  (preprocessNumber p.1 p.2.1).bind (fun k => YasuharaEnvironment.number (p.1,k,p.2.2))

theorem environmentNumber_primrec : Primrec environmentNumber :=
  Primrec.option_bind
    (preprocessNumber_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (YasuharaEnvironment.number_primrec.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))

theorem environmentNumber_encode {n : ℕ} (f : Formula n) (xs : List ℕ) (hl : xs.length = n) :
    environmentNumber (n,Encodable.encode f,xs) =
      some ((Yasuhara.Preprocessing.eliminate f).check (YasuharaEnvironment.assignment xs)) := by
  unfold environmentNumber
  rw [preprocessNumber_encode]
  exact YasuharaEnvironment.number_encode _ xs hl

theorem historical_check_agrees {n : ℕ} (f : Formula n) (ρ : Env n) :
    (Yasuhara.Preprocessing.eliminate f).check ρ = Yasuhara.Iteration.check f ρ := by
  apply YasuharaTruth.bool_eq_of_true_iff
  exact ((QF.check_correct _ _).trans (Yasuhara.Preprocessing.eliminate_correct f ρ)).trans
    (Yasuhara.Iteration.check_correct f ρ).symm

theorem environmentNumber_existing {n : ℕ} (f : Formula n) (xs : List ℕ) (hl : xs.length = n) :
    environmentNumber (n,Encodable.encode f,xs) = YasuharaEnvironment.number (n,Encodable.encode f,xs) := by
  rw [environmentNumber_encode f xs hl,YasuharaEnvironment.number_encode f xs hl,historical_check_agrees]

theorem historical_environment_primrec (n : ℕ) :
    Primrec₂ (fun (f : Formula n) (xs : List ℕ) =>
      (Yasuhara.Preprocessing.eliminate f).check (YasuharaEnvironment.assignment xs)) :=
  (YasuharaEnvironment.check_primrec n).comp ((preprocess_primrec n).comp Primrec.fst) Primrec.snd

/-- Original-language guard is retained before following the historical route. -/
def originalNumber (input : ℕ) : Option Bool :=
  (YasuharaTruth.originalCoreNumber input).bind
    (fun k => (preprocessNumber 0 k).bind YasuharaTruth.closedNumber)

theorem originalNumber_primrec : Primrec originalNumber := by
  have hs : Primrec₂ (fun (_ : ℕ) (k : ℕ) => (preprocessNumber 0 k).bind YasuharaTruth.closedNumber) :=
    Primrec.option_bind (preprocessNumber_primrec.comp (Primrec.const 0) Primrec.snd)
      (YasuharaTruth.closedNumber_primrec.comp Primrec.snd)
  exact Primrec.option_bind YasuharaTruth.originalCoreNumber_primrec hs

theorem originalNumber_encode (f : Original.Syntax 0) :
    originalNumber (Encodable.encode f) = some (Yasuhara.Preprocessing.checkOriginal f) := by
  unfold originalNumber
  rw [YasuharaTruth.originalCoreNumber_encode]
  change (preprocessNumber 0 (Encodable.encode (Original.toCore f))).bind YasuharaTruth.closedNumber = _
  rw [preprocessNumber_encode]
  exact YasuharaTruth.closedNumber_encode _

theorem originalNumber_spec (input : ℕ) :
    originalNumber input = (YasuharaUniformBranches.canonical (α := Original.Syntax 0) input).map
      Yasuhara.Preprocessing.checkOriginal := by
  unfold originalNumber YasuharaTruth.originalCoreNumber
  cases hd : YasuharaUniformBranches.canonical (α := Original.Syntax 0) input with
  | none => rfl
  | some f =>
    change (preprocessNumber 0 (Encodable.encode (Original.toCore f))).bind YasuharaTruth.closedNumber =
      some (Yasuhara.Preprocessing.checkOriginal f)
    rw [preprocessNumber_encode]
    exact YasuharaTruth.closedNumber_encode _

theorem originalNumber_previous (input : ℕ) :
    originalNumber input = YasuharaValidity.historicalNumber input := by
  rw [originalNumber_spec]
  rfl

theorem originalNumber_semantics (f : Original.Syntax 0) :
    originalNumber (Encodable.encode f) = some true ↔ Original.eval f emptyEnv := by
  rw [originalNumber_encode,Option.some.injEq]
  exact Yasuhara.Preprocessing.checkOriginal_correct f

theorem originalNumber_reject (input : ℕ)
    (h : Encodable.decode (α := Original.Syntax 0) input = none) : originalNumber input = none := by
  simp [originalNumber_spec,YasuharaUniformBranches.canonical,h]

def trueSentence (input : ℕ) : Bool := YasuharaTruth.accept (originalNumber input)

theorem trueSentence_primrec : Primrec trueSentence := YasuharaTruth.accept_primrec.comp originalNumber_primrec

theorem trueSentence_agrees (input : ℕ) : trueSentence input = YasuharaTruth.checkNumber input := by
  unfold trueSentence
  rw [originalNumber_previous,YasuharaValidity.historicalNumber_agrees]
  rfl

theorem trueSentence_correct (input : ℕ) : trueSentence input = true ↔ YasuharaTruth.TrueSentenceCode input := by
  rw [trueSentence_agrees]
  exact YasuharaTruth.checkNumber_correct input

theorem historical_truth_primitive_recursive :
    ∃ f : ℕ → Bool,Primrec f ∧ ∀ k,f k = true ↔ YasuharaTruth.TrueSentenceCode k :=
  ⟨trueSentence,trueSentence_primrec,trueSentence_correct⟩

/-- Context insertion at every well-scoped fixed context is primitive recursive. -/
theorem context_plug_primrec : {n m : ℕ} → (c : Context n m) → Primrec c.plug
  | _, _, .hole => Primrec.id
  | n, _, .neg c => (YasuharaIterationBranches.formula_neg_primrec n).comp (context_plug_primrec c)
  | n, _, .conjLeft c q => (YasuharaIterationBranches.binary_formula_primrec n .conj).comp (context_plug_primrec c) (Primrec.const q)
  | n, _, .conjRight q c => (YasuharaIterationBranches.binary_formula_primrec n .conj).comp (Primrec.const q) (context_plug_primrec c)
  | n, _, .disjLeft c q => (YasuharaIterationBranches.binary_formula_primrec n .disj).comp (context_plug_primrec c) (Primrec.const q)
  | n, _, .disjRight q c => (YasuharaIterationBranches.binary_formula_primrec n .disj).comp (Primrec.const q) (context_plug_primrec c)
  | n, _, .impLeft c q => (YasuharaIterationBranches.binary_formula_primrec n .imp).comp (context_plug_primrec c) (Primrec.const q)
  | n, _, .impRight q c => (YasuharaIterationBranches.binary_formula_primrec n .imp).comp (Primrec.const q) (context_plug_primrec c)
  | n, _, .iffLeft c q => (YasuharaIterationBranches.binary_formula_primrec n .iff).comp (context_plug_primrec c) (Primrec.const q)
  | n, _, .iffRight q c => (YasuharaIterationBranches.binary_formula_primrec n .iff).comp (Primrec.const q) (context_plug_primrec c)
  | n, _, .ex c => (YasuharaIterationBranches.formula_ex_primrec n).comp (context_plug_primrec c)
  | n, _, .all c => (YasuharaIterationBranches.formula_all_primrec n).comp (context_plug_primrec c)

theorem contextual_preprocess_primrec {n m : ℕ} (c : Context n m) :
    Primrec (fun f : Formula m => c.plug (Yasuhara.Preprocessing.preprocess f)) :=
  (context_plug_primrec c).comp (preprocess_primrec m)

theorem contextual_preprocess_correct {n m : ℕ} (c : Context n m) (f : Formula m) :
    Formula.Equiv (c.plug (Yasuhara.Preprocessing.preprocess f)) (c.plug f) :=
  Yasuhara.Preprocessing.preprocess_context_correct c f

theorem original_eliminate_primrec (n : ℕ) : Primrec (@Yasuhara.OriginalRoute.eliminate n) :=
  (YasuharaUniformFinish.eliminate_primrec n).comp (toCore_primrec n)

theorem original_positiveDNF_primrec (n : ℕ) : Primrec (@Yasuhara.OriginalRoute.positiveDNF n) :=
  (YasuharaUniformFinish.positiveDNF_primrec n).comp (toCore_primrec n)

theorem original_render_primrec (n : ℕ) : Primrec (@Yasuhara.OriginalRoute.render n) :=
  (YasuharaStep9Computability.render_primrec n).comp (original_positiveDNF_primrec n)

/-- Regression endpoints reuse structural equalities, not truth-table coincidence. -/
theorem prenex_scope_zero (f : Formula 0) :
    prenexNumber 0 (Encodable.encode f) = some (Encodable.encode (Yasuhara.Preprocessing.prenex f)) :=
  prenexNumber_encode f

theorem shifted_zero : successorMap 0 = [] := rfl

theorem shifted_three : successorMap 3 = [1,2,3] := rfl

theorem double_negation_retained (c : Code) :
    (negateCode (negateCode c)).2 = Encoding.Token.neg :: Encoding.Token.neg :: c.2 := rfl

theorem existential_empty_prefix (n : ℕ) (ts : TermTokens) :
    existentialPair n ([],ts) = matrixPair n ts := rfl

theorem existential_polarities (r : ENPair) :
    enTick false r = (enPush false r.1,enPush true (enPush false r.1)) := rfl

theorem universal_polarities (r : ENPair) :
    enTick true r = (enPush true (enPush false r.2),enPush false r.2) := rfl

theorem alternating_preprocess (p : Formula 2) :
    preprocessNumber 0 (Encodable.encode (Formula.all (Formula.ex p))) =
      some (Encodable.encode (Yasuhara.Preprocessing.preprocess (Formula.all (Formula.ex p)))) :=
  preprocessNumber_encode _

theorem biconditional_exact {n : ℕ} (p q : Formula n) :
    prenexNumber n (Encodable.encode (Formula.iff p q)) =
      some (Encodable.encode (Yasuhara.Preprocessing.combine .conj
        (Yasuhara.Preprocessing.combine .disj (Yasuhara.Preprocessing.prenex p).negate (Yasuhara.Preprocessing.prenex q))
        (Yasuhara.Preprocessing.combine .disj (Yasuhara.Preprocessing.prenex q).negate (Yasuhara.Preprocessing.prenex p)))) :=
  prenexNumber_encode _

theorem prenex_render_primrec (n : ℕ) :
    Primrec (fun f : Formula n => (Yasuhara.Preprocessing.prenex f).render) :=
  (YasuharaPrenexRenaming.render_primrec n).comp (prenex_primrec n)

theorem final_render_primrec (n : ℕ) :
    Primrec (fun f : Formula n => Yasuhara.Step9.embedQF (Yasuhara.Preprocessing.eliminate f)) :=
  (YasuharaIterationBranches.embedQF_primrec n).comp (eliminate_primrec n)

theorem final_render_no_quantifiers {n : ℕ} (f : Formula n) :
    (Yasuhara.Step9.embedQF (Yasuhara.Preprocessing.eliminate f)).quantifierCount = 0 :=
  Yasuhara.Step9.embedQF_quantifiers _


/-- Equality-only output rendering, including the binders hidden in abbreviations. -/
theorem equality_primrec (n : ℕ) : Primrec₂ (@Original.Syntax.eq n) := by
  apply syntax_primrec_of_encoded (fun p : Term n × Term n => Original.Syntax.eq p.1 p.2)
  exact Primrec.list_cons.comp (Primrec.const Encoding.Token.eq)
    (Primrec.list_append.comp ((term_token_encode_primrec n).comp Primrec.fst)
      ((term_token_encode_primrec n).comp Primrec.snd))

theorem less_primrec (n : ℕ) : Primrec₂ (@Original.less n) := by
  have hl := YasuharaRenaming.term_rename_primrec (Fin.succ : Fin n → Fin (n+1))
  exact (syntax_ex_primrec n).comp ((equality_primrec (n+1)).comp
    ((term_add_primrec (n+1)).comp (hl.comp Primrec.fst) (Primrec.const (Term.succ (Term.var 0))))
    (hl.comp Primrec.snd))

theorem congruent_primrec (n : ℕ) :
    Primrec (fun p : ℕ × Term n × Term n => Original.congruent p.1 p.2.1 p.2.2) := by
  have hl := YasuharaRenaming.term_rename_primrec (Fin.succ : Fin n → Fin (n+1))
  have hs : Primrec (fun p : ℕ × Term n × Term n => Term.rename Fin.succ p.2.1) :=
    hl.comp (Primrec.fst.comp Primrec.snd)
  have ht : Primrec (fun p : ℕ × Term n × Term n => Term.rename Fin.succ p.2.2) :=
    hl.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec (fun p : ℕ × Term n × Term n => Term.scale p.1 (Term.var 0 : Term (n+1))) :=
    (scale_primrec (n+1)).comp Primrec.fst (Primrec.const (Term.var 0 : Term (n+1)))
  exact (syntax_ex_primrec n).comp ((syntax_disj_primrec (n+1)).comp
    ((equality_primrec (n+1)).comp hs ((term_add_primrec (n+1)).comp ht hx))
    ((equality_primrec (n+1)).comp ht ((term_add_primrec (n+1)).comp hs hx)))

def expandPositive {n : ℕ} (a : Yasuhara.PositiveAtom n) : Original.Syntax n :=
  Sum.elim (fun p => Original.less p.1 p.2)
    (fun p => Original.congruent p.1.val p.2.1 p.2.2) (YasuharaLiterals.positiveEquiv n a)

theorem expandPositive_primrec (n : ℕ) : Primrec (@expandPositive n) := by
  have hr : Primrec (fun p : PositiveCoefficient × Term n × Term n =>
      Original.congruent p.1.val p.2.1 p.2.2) :=
    (congruent_primrec n).comp ((positiveCoefficient_value_primrec.comp Primrec.fst).pair Primrec.snd)
  have hl : Primrec (fun p : Term n × Term n => Original.less p.1 p.2) := less_primrec n
  exact (YasuharaIterationBranches.sumElim_primrec _ _ hl hr).comp (YasuharaLiterals.positive_fields_primrec n)

theorem expandPositive_exact {n : ℕ} (a : Yasuhara.PositiveAtom n) :
    expandPositive a = Original.expandAtom a.toAtom := by cases a <;> rfl

def expandedClause {n : ℕ} (c : Yasuhara.Clause n) : Original.Syntax n :=
  c.foldr (fun a r => .conj (expandPositive a) r) (.eq .zero .zero)

def expandedDNF {n : ℕ} (d : Yasuhara.DNF n) : Original.Syntax n :=
  d.foldr (fun c r => .disj (expandedClause c) r) (.neg (.eq .zero .zero))

theorem expandedClause_primrec (n : ℕ) : Primrec (@expandedClause n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Clause n) (p : Yasuhara.PositiveAtom n × Original.Syntax n) =>
      Original.Syntax.conj (expandPositive p.1) p.2) :=
    (syntax_conj_primrec n).comp ((expandPositive_primrec n).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const (Original.Syntax.eq .zero .zero)) hs

theorem expandedDNF_primrec (n : ℕ) : Primrec (@expandedDNF n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.DNF n) (p : Yasuhara.Clause n × Original.Syntax n) =>
      Original.Syntax.disj (expandedClause p.1) p.2) :=
    (syntax_disj_primrec n).comp ((expandedClause_primrec n).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const (Original.Syntax.neg (.eq .zero .zero))) hs

theorem expandedClause_exact {n : ℕ} (c : Yasuhara.Clause n) :
    expandedClause c = Original.expand (Yasuhara.Step5.guardsFormula c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change Original.Syntax.conj (expandPositive a) (expandedClause c) = _
    rw [expandPositive_exact,ih]; rfl

theorem expandedDNF_exact {n : ℕ} (d : Yasuhara.DNF n) :
    expandedDNF d = Original.expand (Yasuhara.Step9.render d) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change Original.Syntax.disj (expandedClause c) (expandedDNF d) = _
    rw [expandedClause_exact,ih]; rfl

theorem original_expanded_primrec (n : ℕ) : Primrec (@Yasuhara.OriginalRoute.expanded n) :=
  ((expandedDNF_primrec n).comp (original_positiveDNF_primrec n)).of_eq
    (fun f => expandedDNF_exact (Yasuhara.OriginalRoute.positiveDNF f))

/-- An injective, constructor-preserving rendering of the elementary grammar. -/
def elementaryFormula {n : ℕ} : Elementary n → Formula n
  | .atom a => .atom a
  | .conj p q => .conj (elementaryFormula p) (elementaryFormula q)
  | .disj p q => .disj (elementaryFormula p) (elementaryFormula q)

theorem elementaryFormula_correct {n : ℕ} (p : Elementary n) (ρ : Env n) :
    (elementaryFormula p).eval ρ ↔ p.eval ρ := by
  induction p <;> simp_all [elementaryFormula,Formula.eval,Elementary.eval]

def elementaryClauseFormula {n : ℕ} (c : Yasuhara.Clause n) : Formula n :=
  c.foldr (fun a r => .conj (.atom a.toAtom) r) (.atom (.lt .zero (.succ .zero)))

def elementaryDNFFormula {n : ℕ} (d : Yasuhara.DNF n) : Formula n :=
  d.foldr (fun c r => .disj (elementaryClauseFormula c) r) (.atom (.lt .zero .zero))

theorem elementaryClauseFormula_exact {n : ℕ} (c : Yasuhara.Clause n) :
    elementaryClauseFormula c = elementaryFormula (Yasuhara.OriginalRoute.clauseElementary c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change Formula.conj (.atom a.toAtom) (elementaryClauseFormula c) = _
    rw [ih]; rfl

theorem elementaryDNFFormula_exact {n : ℕ} (d : Yasuhara.DNF n) :
    elementaryDNFFormula d = elementaryFormula (Yasuhara.OriginalRoute.dnfElementary d) := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    change Formula.disj (elementaryClauseFormula c) (elementaryDNFFormula d) = _
    rw [elementaryClauseFormula_exact,ih]; rfl

theorem positiveAtomFormula_primrec (n : ℕ) :
    Primrec (fun a : Yasuhara.PositiveAtom n => Formula.atom a.toAtom) :=
  (YasuharaIterationBranches.embedQF_primrec n).comp
    ((qf_atom_primrec n).comp (YasuharaLiterals.positive_toAtom_primrec n))

theorem elementaryClauseFormula_primrec (n : ℕ) : Primrec (@elementaryClauseFormula n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.Clause n) (p : Yasuhara.PositiveAtom n × Formula n) =>
      Formula.conj (.atom p.1.toAtom) p.2) :=
    (YasuharaIterationBranches.binary_formula_primrec n .conj).comp
      ((positiveAtomFormula_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const (Formula.atom (.lt .zero (.succ .zero)))) hs

theorem elementaryDNFFormula_primrec (n : ℕ) : Primrec (@elementaryDNFFormula n) := by
  have hs : Primrec₂ (fun (_ : Yasuhara.DNF n) (p : Yasuhara.Clause n × Formula n) =>
      Formula.disj (elementaryClauseFormula p.1) p.2) :=
    (YasuharaIterationBranches.binary_formula_primrec n .disj).comp
      ((elementaryClauseFormula_primrec n).comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const (Formula.atom (.lt .zero .zero))) hs

theorem original_elementary_render_primrec (n : ℕ) :
    Primrec (fun f : Original.Syntax n => elementaryFormula (Yasuhara.OriginalRoute.elementary f)) :=
  ((elementaryDNFFormula_primrec n).comp (original_positiveDNF_primrec n)).of_eq
    (fun f => elementaryDNFFormula_exact (Yasuhara.OriginalRoute.positiveDNF f))


/-- Validity also follows the actual preprocessing implementation before elimination. -/
def validityNumber (n input : ℕ) : Option Bool :=
  (YasuharaValidity.closeNumber n input).bind originalNumber

theorem validityNumber_primrec : Primrec₂ validityNumber :=
  Primrec.option_bind YasuharaValidity.closeNumber_primrec (originalNumber_primrec.comp Primrec.snd)

theorem validityNumber_previous (n input : ℕ) :
    validityNumber n input = YasuharaValidity.validityNumber n input := by
  unfold validityNumber YasuharaValidity.validityNumber
  have he : originalNumber = YasuharaTruth.originalNumber := by
    funext k
    rw [originalNumber_previous,YasuharaValidity.historicalNumber_agrees]
  rw [he]

theorem validityNumber_encode {n : ℕ} (f : Original.Syntax n) :
    validityNumber n (Encodable.encode f) = some (Yasuhara.OriginalRoute.checkValid f) := by
  rw [validityNumber_previous]
  exact YasuharaValidity.validityNumber_encode f

/-- Primitive recursiveness of the exact rendered existential form, for either polarity. -/
theorem toExistential_render_primrec (n : ℕ) :
    Primrec₂ (fun (p : Prenex n) b => (Yasuhara.Preprocessing.toExistential p b).render) := by
  change Primrec (fun p : Prenex n × Bool => (Yasuhara.Preprocessing.toExistential p.1 p.2).render)
  apply Primrec.encode_iff.mp
  have he : Primrec (fun p : Prenex n × Bool => enCode (Yasuhara.Preprocessing.toExistential p.1 p.2)) :=
    toExistential_code_primrec n
  exact (pack_primrec.comp (enRender_primrec.comp he)).of_eq
    (fun p => by rw [enRender_exact]; rfl)

theorem prenexNumber_computable : Computable₂ prenexNumber := prenexNumber_primrec.to_comp

theorem preprocessNumber_computable : Computable₂ preprocessNumber := preprocessNumber_primrec.to_comp

theorem eliminateNumber_computable : Computable₂ eliminateNumber := eliminateNumber_primrec.to_comp

theorem environmentNumber_computable : Computable environmentNumber := environmentNumber_primrec.to_comp

theorem originalNumber_computable : Computable originalNumber := originalNumber_primrec.to_comp

theorem validityNumber_computable : Computable₂ validityNumber := validityNumber_primrec.to_comp


/-- The descriptor retains the entire existential-form syntax. -/
theorem dnfCode_injective (n : ℕ) : Function.Injective (@YasuharaUniformLiterals.dnfCode n) := by
  intro d e h
  have he := congrArg Encodable.encode h
  rw [YasuharaUniformLiterals.dnfCode_encode,YasuharaUniformLiterals.dnfCode_encode] at he
  exact YasuharaLiterals.packDNF_injective n he

theorem enCode_injective : {n : ℕ} → (p q : Yasuhara.Preprocessing.ExistentialForm n) →
    enCode p = enCode q → p = q
  | n, .matrix d, .matrix e, h => by
    have he : YasuharaUniformLiterals.dnfCode d = YasuharaUniformLiterals.dnfCode e := congrArg Prod.snd h
    have hd := dnfCode_injective n he
    rw [hd]
  | _, .matrix _, .ex _, h => by
    have he := congrArg Prod.fst h
    change [] = _ :: _ at he
    cases he
  | _, .matrix _, .neg _, h => by
    have he := congrArg Prod.fst h
    change [] = _ :: _ at he
    cases he
  | _, .ex _, .matrix _, h => by
    have he := congrArg Prod.fst h
    change _ :: _ = [] at he
    cases he
  | _, .neg _, .matrix _, h => by
    have he := congrArg Prod.fst h
    change _ :: _ = [] at he
    cases he
  | _, .ex p, .ex q, h => by
    have hf := congrArg (fun c : ENCode => c.1) h
    have hs := congrArg (fun c : ENCode => c.2) h
    change false :: (enCode p).1 = false :: (enCode q).1 at hf
    change (enCode p).2 = (enCode q).2 at hs
    have he : enCode p = enCode q := Prod.ext (List.cons.inj hf).2 hs
    exact congrArg Yasuhara.Preprocessing.ExistentialForm.ex (enCode_injective p q he)
  | _, .neg p, .neg q, h => by
    have hf := congrArg (fun c : ENCode => c.1) h
    have hs := congrArg (fun c : ENCode => c.2) h
    change true :: (enCode p).1 = true :: (enCode q).1 at hf
    change (enCode p).2 = (enCode q).2 at hs
    have he : enCode p = enCode q := Prod.ext (List.cons.inj hf).2 hs
    exact congrArg Yasuhara.Preprocessing.ExistentialForm.neg (enCode_injective p q he)
  | _, .ex _, .neg _, h => by
    have he := (List.cons.inj (congrArg Prod.fst h)).1
    cases he
  | _, .neg _, .ex _, h => by
    have he := (List.cons.inj (congrArg Prod.fst h)).1
    cases he

theorem existentialNumber_decode {n : ℕ} (p : Prenex n) (b : Bool) :
    (existentialNumber n (Encodable.encode p,b)).bind (Encodable.decode (α := ENCode)) =
      some (enCode (Yasuhara.Preprocessing.toExistential p b)) := by
  rw [existentialNumber_encode]
  exact Encodable.encodek _

theorem elementaryFormula_injective (n : ℕ) : Function.Injective (@elementaryFormula n) := by
  intro p
  induction p with
  | atom a =>
    intro q h
    cases q with
    | atom b => exact congrArg Elementary.atom (Formula.atom.inj h)
    | conj _ _ => cases h
    | disj _ _ => cases h
  | conj p q hp hq =>
    intro r h
    cases r with
    | atom _ => cases h
    | conj a b =>
      have he := Formula.conj.inj h
      exact congrArg₂ Elementary.conj (hp he.1) (hq he.2)
    | disj _ _ => cases h
  | disj p q hp hq =>
    intro r h
    cases r with
    | atom _ => cases h
    | conj _ _ => cases h
    | disj a b =>
      have he := Formula.disj.inj h
      exact congrArg₂ Elementary.disj (hp he.1) (hq he.2)

end YuTong.Presburger.ComputabilityFoundation.YasuharaCompletion
