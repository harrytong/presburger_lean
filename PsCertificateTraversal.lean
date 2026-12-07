module

public import PsWitnessDispatch

/-!
Fuel-bounded numeric traversal of the existing Ps certificate stream.
Each fixed fuel gives a primitive-recursive function of scope and input.
The all-input specification is parsing followed by proof checking, retaining
unconsumed input on success. Uniform-in-fuel primitive recursiveness and the
canonical decode/checkCode wrappers are not claimed here.
Awaiting local Lean compilation and kernel axiom audit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace YuTong.Presburger
namespace PsCertificates
namespace Traversal

abbrev Result := ℕ × List ℕ
abbrev Output := Option Result
abbrev Recursor := ℕ → List ℕ → Output
abbrev MPArgs := ℕ × ℕ × List ℕ

/-- Attach the remaining stream only if the computed formula is accepted. -/
def attach (r : Option ℕ) (tail : List ℕ) : Output :=
  r.map (fun k => (k, tail))

theorem attach_primrec : Primrec₂ attach := by
  have h : Primrec₂ (fun (p : Option ℕ × List ℕ) (k : ℕ) => (k, p.2)) :=
    Primrec.snd.pair (Primrec.snd.comp Primrec.fst)
  exact Primrec.option_map Primrec.fst h

/-- The comparison stage receives the original mp annotations in canonical form. -/
def mpFinish (targets : Computation.MPTargets) (p : Result × Result) : Output :=
  attach (Computation.ruleGate targets (some p.1.1, some p.2.1)) p.2.2

theorem mpFinish_primrec : Primrec₂ mpFinish := by
  have hmajor : Primrec (fun p : Computation.MPTargets × (Result × Result) => some p.2.1.1) :=
    Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hminor : Primrec (fun p : Computation.MPTargets × (Result × Result) => some p.2.2.1) :=
    Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  exact attach_primrec.comp
    (Computation.ruleGate_primrec.comp Primrec.fst (hmajor.pair hminor))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

def mpContinue (rec : Recursor) (p : ℕ × Computation.MPTargets) (major : Result) : Output :=
  (rec p.1 major.2).bind (fun minor => mpFinish p.2 (major, minor))

theorem mpContinue_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (mpContinue rec) := by
  have h : Primrec₂ (fun (p : (ℕ × Computation.MPTargets) × Result) (minor : Result) =>
      mpFinish p.1.2 (p.2, minor)) :=
    mpFinish_primrec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.option_bind
    (hr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) h

def mpStart (rec : Recursor) (p : ℕ × List ℕ) (targets : Computation.MPTargets) : Output :=
  (rec p.1 p.2).bind (fun major => mpContinue rec (p.1, targets) major)

theorem mpStart_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (mpStart rec) := by
  have h : Primrec₂ (fun (p : (ℕ × List ℕ) × Computation.MPTargets) (major : Result) =>
      mpContinue rec (p.1.1, p.2) major) :=
    (mpContinue_primrec rec hr).comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  exact Primrec.option_bind
    (hr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) h

def mpBranch (rec : Recursor) (n : ℕ) (p : MPArgs) : Output :=
  (Computation.mpTargets n (p.1, p.2.1)).bind (mpStart rec (n, p.2.2))

theorem mpBranch_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (mpBranch rec) := by
  have h : Primrec₂ (fun (p : ℕ × MPArgs) (targets : Computation.MPTargets) =>
      mpStart rec (p.1, p.2.2.2) targets) :=
    (mpStart_primrec rec hr).comp
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
  exact Primrec.option_bind
    (Computation.mpTargets_primrec.comp Primrec.fst
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) h

def ugBranch (n : ℕ) (r : Output) : Output :=
  r.bind (fun p => attach (Computation.numberAll n p.1) p.2)

theorem ugBranch_primrec : Primrec₂ ugBranch := by
  have h : Primrec₂ (fun (p : ℕ × Output) (body : Result) =>
      attach (Computation.numberAll p.1 body.1) body.2) :=
    attach_primrec.comp
      (Computation.numberAll_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_bind Primrec.snd h

/-- Missing payload fields fail before any padded-field interpretation. -/
def leafBranch (op : ℕ → ℕ → Option ℕ) (n : ℕ) (xs : List ℕ) : Output :=
  match xs with
  | [] => none
  | w :: rest => attach (op n w) rest

theorem leafBranch_primrec (op : ℕ → ℕ → Option ℕ) (ho : Primrec₂ op) :
    Primrec₂ (leafBranch op) := by
  have h : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) => attach (op p.1 q.1) q.2) :=
    attach_primrec.comp (ho.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq (fun p => by
    rcases p with ⟨param, xs⟩
    cases xs <;> rfl)

def mpSecond (rec : Recursor) (p : ℕ × ℕ) (xs : List ℕ) : Output :=
  match xs with
  | [] => none
  | b :: rest => mpBranch rec p.1 (p.2, b, rest)

theorem mpSecond_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (mpSecond rec) := by
  have h : Primrec₂ (fun (p : (ℕ × ℕ) × List ℕ) (q : ℕ × List ℕ) =>
      mpBranch rec p.1.1 (p.1.2, q.1, q.2)) :=
    (mpBranch_primrec rec hr).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq (fun p => by
    rcases p with ⟨param, xs⟩
    cases xs <;> rfl)

def mpHeader (rec : Recursor) (n : ℕ) (xs : List ℕ) : Output :=
  match xs with
  | [] => none
  | a :: rest => mpSecond rec (n, a) rest

theorem mpHeader_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (mpHeader rec) := by
  have h : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) =>
      mpSecond rec (p.1, q.1) q.2) :=
    (mpSecond_primrec rec hr).comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq (fun p => by
    rcases p with ⟨param, xs⟩
    cases xs <;> rfl)

def dispatch (rec : Recursor) (n : ℕ) (p : ℕ × List ℕ) : Output :=
  if p.1 = 0 then leafBranch WitnessDispatch.arithmeticPacked n p.2 else
  if p.1 = 1 then leafBranch WitnessDispatch.logicalPacked n p.2 else
  if p.1 = 2 then mpHeader rec n p.2 else
  if p.1 = 3 then ugBranch n (rec (n + 1) p.2) else none

theorem dispatch_primrec (rec : Recursor) (hr : Primrec₂ rec) :
    Primrec₂ (dispatch rec) := by
  have ha : Primrec (fun p : ℕ × (ℕ × List ℕ) => leafBranch WitnessDispatch.arithmeticPacked p.1 p.2.2) :=
    (leafBranch_primrec _ WitnessDispatch.arithmeticPacked_primrec).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hl : Primrec (fun p : ℕ × (ℕ × List ℕ) => leafBranch WitnessDispatch.logicalPacked p.1 p.2.2) :=
    (leafBranch_primrec _ WitnessDispatch.logicalPacked_primrec).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun p : ℕ × (ℕ × List ℕ) => mpHeader rec p.1 p.2.2) :=
    (mpHeader_primrec rec hr).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hu : Primrec (fun p : ℕ × (ℕ × List ℕ) => ugBranch p.1 (rec (p.1 + 1) p.2.2)) :=
    ugBranch_primrec.comp Primrec.fst
      (hr.comp (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)) ha
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)) hl
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2)) hm
        (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3)) hu (Primrec.const none))))

def step (rec : Recursor) (n : ℕ) (xs : List ℕ) : Output :=
  match xs with
  | [] => none
  | tag :: rest => dispatch rec n (tag, rest)

theorem step_primrec (rec : Recursor) (hr : Primrec₂ rec) : Primrec₂ (step rec) := by
  have h : Primrec₂ (fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) => dispatch rec p.1 q) :=
    (dispatch_primrec rec hr).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_casesOn Primrec.snd (Primrec.const none) h).of_eq (fun p => by
    rcases p with ⟨param, xs⟩
    cases xs <;> rfl)

/-- Both mp children receive the predecessor fuel, as in Numeric.parse. -/
def traverse : ℕ → Recursor
  | 0 => fun _ _ => none
  | fuel + 1 => step (traverse fuel)

theorem traverse_fixed_primrec (fuel : ℕ) : Primrec₂ (traverse fuel) := by
  induction fuel with
  | zero => exact Primrec.const none
  | succ fuel ih => exact step_primrec (traverse fuel) ih

theorem traverse_fixed_computable (fuel : ℕ) : Computable₂ (traverse fuel) :=
  (traverse_fixed_primrec fuel).to_comp

/-- Proof checking is applied only after the reference parser returns a tree. -/
def checkedParse {n : ℕ} (r : Option (Certificate n × List ℕ)) : Output :=
  r.bind (fun p => (check p.1).map (fun A => (Numeric.formulaCode A, p.2)))

theorem mpTargets_eq (n a b : ℕ) :
    Computation.mpTargets n (a, b) = (Numeric.formulaDecode n a).bind (fun A =>
      (Numeric.formulaDecode n b).map (fun B =>
        (Numeric.formulaCode (.imp A B), Numeric.formulaCode A, Numeric.formulaCode B))) := by
  simp only [Computation.mpTargets, Computation.numberImp_eq, Computation.normalizeFormula_eq]
  cases Numeric.formulaDecode n a <;> cases Numeric.formulaDecode n b <;> rfl

/-- Numeric comparison of accepted children agrees with the typed mp branch. -/
theorem mpFinish_check {n : ℕ} (A B : Original.Syntax n) (p q : Certificate n)
    (tail mid : List ℕ) :
    ((check p).map (fun C => (Numeric.formulaCode C, mid))).bind (fun major =>
      ((check q).map (fun C => (Numeric.formulaCode C, tail))).bind (fun minor =>
        mpFinish (Numeric.formulaCode (.imp A B), Numeric.formulaCode A, Numeric.formulaCode B)
          (major, minor))) =
      (check (.mp A B p q)).map (fun C => (Numeric.formulaCode C, tail)) := by
  have h := congrArg (fun r : Option ℕ => attach r tail) (Computation.mpNumber_check A B p q)
  simp only [Computation.mpNumber, Computation.mpTargets_code, Option.bind_some] at h
  cases hp : check p <;> cases hq : check q <;>
    simpa [mpFinish, attach, Computation.ruleGate, hp, hq, Option.map_map, Function.comp_def] using h

/-- The mp parser branch, expressed using a supplied reference parser. -/
def referenceMP {n : ℕ} (parse : List ℕ → Option (Certificate n × List ℕ))
    (a b : ℕ) (rest : List ℕ) : Option (Certificate n × List ℕ) := do
  let A ← Numeric.formulaDecode n a
  let B ← Numeric.formulaDecode n b
  let (p, mid) ← parse rest
  let (q, tail) ← parse mid
  pure (.mp A B p q, tail)

theorem mpBranch_spec (rec : Recursor) (n : ℕ)
    (parse : List ℕ → Option (Certificate n × List ℕ))
    (hr : ∀ xs, rec n xs = checkedParse (parse xs)) (a b : ℕ) (rest : List ℕ) :
    mpBranch rec n (a, b, rest) = checkedParse (referenceMP parse a b rest) := by
  simp only [mpBranch, mpTargets_eq]
  cases ha : Numeric.formulaDecode n a with
  | none => simp [ha, checkedParse, referenceMP]
  | some A =>
    cases hb : Numeric.formulaDecode n b with
    | none => simp [ha, hb, checkedParse, referenceMP]
    | some B =>
      change (rec n rest).bind (fun major => (rec n major.2).bind (fun minor =>
        mpFinish (Numeric.formulaCode (.imp A B), Numeric.formulaCode A, Numeric.formulaCode B)
          (major, minor))) = checkedParse (referenceMP parse a b rest)
      rw [hr rest]
      cases hp : parse rest with
      | none => simp [hp, checkedParse, referenceMP, ha, hb]
      | some p =>
        rcases p with ⟨p, mid⟩
        cases hc : check p with
        | none =>
          cases hq : parse mid with
          | none => simp [checkedParse, hp, hc, referenceMP, ha, hb, hq]
          | some q =>
            rcases q with ⟨q, tail⟩
            simp [checkedParse, hp, hc, referenceMP, ha, hb, hq, check, resultMatches]
        | some C =>
          change ((check p).map (fun D => (Numeric.formulaCode D, mid))).bind (fun major =>
            (rec n major.2).bind (fun minor =>
              mpFinish (Numeric.formulaCode (.imp A B), Numeric.formulaCode A,
                Numeric.formulaCode B) (major, minor))) =
            checkedParse (referenceMP parse a b rest)
          rw [hc]
          change (rec n mid).bind (fun minor =>
            mpFinish (Numeric.formulaCode (.imp A B), Numeric.formulaCode A,
              Numeric.formulaCode B) ((Numeric.formulaCode C, mid), minor)) =
            checkedParse (referenceMP parse a b rest)
          rw [hr mid]
          cases hq : parse mid with
          | none => simp [checkedParse, hq, referenceMP, ha, hb, hp]
          | some q =>
            rcases q with ⟨q, tail⟩
            simpa [checkedParse, referenceMP, ha, hb, hp, hq, hc] using
              mpFinish_check A B p q tail mid

theorem ugBranch_spec {n : ℕ} (r : Option (Certificate (n + 1) × List ℕ)) :
    ugBranch n (checkedParse r) = checkedParse (r.map (fun p => (Certificate.ug p.1, p.2))) := by
  cases r with
  | none => rfl
  | some p =>
    rcases p with ⟨p, tail⟩
    cases hc : check p with
    | none => simp [ugBranch, checkedParse, check, hc]
    | some A => simp [ugBranch, checkedParse, check, hc, attach, Computation.numberAll_code]

/-- All streams, scopes, and fuel bounds; no well-formedness premise. -/
theorem traverse_spec (fuel n : ℕ) (xs : List ℕ) :
    traverse fuel n xs = checkedParse (Numeric.parse fuel n xs) := by
  induction fuel generalizing n xs with
  | zero => rfl
  | succ fuel ih =>
    rcases xs with _ | ⟨tag, rest⟩
    · rfl
    rcases tag with _ | (_ | (_ | (_ | tag)))
    · cases rest with
      | nil => rfl
      | cons w rest =>
        simp only [traverse, step, dispatch, leafBranch]
        rw [WitnessDispatch.arithmeticPacked_eq]
        cases hw : Numeric.arithmeticDecode w with
        | none => simp [attach, Numeric.parse, checkedParse, hw]
        | some w => simp [attach, Numeric.parse, checkedParse, hw, Function.comp_def]
    · cases rest with
      | nil => rfl
      | cons w rest =>
        simp only [traverse, step, dispatch, leafBranch]
        rw [WitnessDispatch.logicalPacked_check]
        cases hw : Numeric.logicalDecode n w with
        | none => simp [attach, Numeric.parse, checkedParse, hw]
        | some w => simp [attach, Numeric.parse, checkedParse, hw, Function.comp_def]
    · rcases rest with _ | ⟨a, rest⟩
      · rfl
      rcases rest with _ | ⟨b, rest⟩
      · rfl
      simpa [traverse, step, dispatch, mpHeader, mpSecond, Numeric.parse, referenceMP] using
        mpBranch_spec (traverse fuel) n (Numeric.parse fuel n) (ih n) a b rest
    · have hu := ugBranch_spec (Numeric.parse fuel (n + 1) rest)
      cases hp : Numeric.parse fuel (n + 1) rest <;>
        simpa [traverse, step, dispatch, Numeric.parse, ih, hp] using hu
    · simp [traverse, step, dispatch, Numeric.parse, checkedParse]

/-- Successful output carries both an original parsed proof and its checked formula. -/
theorem traverse_some_iff (fuel n k : ℕ) (xs tail : List ℕ) :
    traverse fuel n xs = some (k, tail) ↔
      ∃ (c : Certificate n) (A : Original.Syntax n),
        Numeric.parse fuel n xs = some (c, tail) ∧ check c = some A ∧ Numeric.formulaCode A = k := by
  rw [traverse_spec]
  cases hp : Numeric.parse fuel n xs with
  | none => simp [checkedParse]
  | some p =>
    rcases p with ⟨c, rest⟩
    cases hc : check c <;> simp [checkedParse, hc, and_assoc, and_comm]

theorem traverse_derives (fuel n k : ℕ) (xs tail : List ℕ)
    (h : traverse fuel n xs = some (k, tail)) :
    ∃ A : Original.Syntax n, Numeric.formulaCode A = k ∧ PsCalculus.Derives PsCalculus.PsTheory A := by
  obtain ⟨c, A, _, hc, he⟩ := (traverse_some_iff fuel n k xs tail).mp h
  exact ⟨A, he, check_sound c hc⟩

theorem traverse_valid (fuel n k : ℕ) (xs tail : List ℕ)
    (h : traverse fuel n xs = some (k, tail)) :
    ∃ A : Original.Syntax n, Numeric.formulaCode A = k ∧ PsLogic.Valid A := by
  obtain ⟨A, he, hd⟩ := traverse_derives fuel n k xs tail h
  exact ⟨A, he, PsCalculus.derives_sound PsCalculus.psTheory_valid hd⟩

/-- Encoded certificates preserve every suffix, including when checking rejects them. -/
theorem traverse_encode {n : ℕ} (c : Certificate n) (fuel : ℕ) (rest : List ℕ)
    (hf : nodes c ≤ fuel) :
    traverse fuel n (Numeric.encodeList c ++ rest) =
      (check c).map (fun A => (Numeric.formulaCode A, rest)) := by
  rw [traverse_spec, Numeric.parse_encode c fuel rest hf]
  rfl

/-- Full consumption of the stream. Canonical re-encoding is a later wrapper. -/
def finish (r : Output) : Option ℕ :=
  r.bind (fun p => if p.2 = [] then some p.1 else none)

theorem finish_primrec : Primrec finish := by
  have h : Primrec₂ (fun (_ : Output) (p : Result) => if p.2 = [] then some p.1 else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)
  exact Primrec.option_bind Primrec.id h

/-- A complete-input check with a fixed fuel parameter. -/
def boundedRun (fuel n : ℕ) (xs : List ℕ) : Option ℕ := finish (traverse fuel n xs)

theorem boundedRun_primrec (fuel : ℕ) : Primrec₂ (boundedRun fuel) :=
  finish_primrec.comp (traverse_fixed_primrec fuel)

def boundedPacked (fuel n k : ℕ) : Option ℕ :=
  (Numeric.unpackFields k).bind (boundedRun fuel n)

theorem boundedPacked_primrec (fuel : ℕ) : Primrec₂ (boundedPacked fuel) := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) (xs : List ℕ) => boundedRun fuel p.1 xs) :=
    (boundedRun_primrec fuel).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.option_bind (Numeric.unpackFields_primrec.comp Primrec.snd) h

theorem boundedPacked_computable (fuel : ℕ) : Computable₂ (boundedPacked fuel) :=
  (boundedPacked_primrec fuel).to_comp

theorem boundedPacked_pack (fuel n : ℕ) (xs : List ℕ) :
    boundedPacked fuel n (Numeric.packFields xs) = boundedRun fuel n xs := by
  simp [boundedPacked, Numeric.unpackFields_pack]

theorem boundedRun_encode {n : ℕ} (c : Certificate n) (fuel : ℕ) (hf : nodes c ≤ fuel) :
    boundedRun fuel n (Numeric.encodeList c) = (check c).map Numeric.formulaCode := by
  have h := traverse_encode c fuel [] hf
  simp only [List.append_nil] at h
  rw [boundedRun, h]
  cases check c <;> rfl

theorem boundedPacked_encode {n : ℕ} (c : Certificate n) (fuel : ℕ) (hf : nodes c ≤ fuel) :
    boundedPacked fuel n (Numeric.encode c) = (check c).map Numeric.formulaCode := by
  rw [Numeric.encode, boundedPacked_pack, boundedRun_encode c fuel hf]

def run (n : ℕ) (xs : List ℕ) : Option ℕ := finish (traverse xs.length n xs)

theorem finish_some_iff (r : Output) (k : ℕ) : finish r = some k ↔ r = some (k, []) := by
  cases r with
  | none => simp [finish]
  | some p =>
    rcases p with ⟨a, rest⟩
    cases rest <;> simp [finish]

theorem run_some_iff (n k : ℕ) (xs : List ℕ) :
    run n xs = some k ↔ ∃ (c : Certificate n) (A : Original.Syntax n),
      Numeric.parse xs.length n xs = some (c, []) ∧ check c = some A ∧ Numeric.formulaCode A = k := by
  rw [run, finish_some_iff, traverse_some_iff]

theorem run_encode {n : ℕ} (c : Certificate n) :
    run n (Numeric.encodeList c) = (check c).map Numeric.formulaCode := by
  have h := traverse_encode c (Numeric.encodeList c).length [] (Numeric.nodes_le_length c)
  simp only [List.append_nil] at h
  rw [run, h]
  cases check c <;> rfl

theorem run_derives {n : ℕ} (xs : List ℕ) (A : Original.Syntax n)
    (h : run n xs = some (Numeric.formulaCode A)) : PsCalculus.Derives PsCalculus.PsTheory A := by
  obtain ⟨c, B, _, hc, he⟩ := (run_some_iff n (Numeric.formulaCode A) xs).mp h
  have hBA : B = A := Computation.formulaCode_injective n he
  subst B
  exact check_sound c hc

theorem run_complete {n : ℕ} (A : Original.Syntax n)
    (h : PsCalculus.Derives PsCalculus.PsTheory A) :
    ∃ xs, run n xs = some (Numeric.formulaCode A) := by
  obtain ⟨c, hc⟩ := check_complete h
  exact ⟨Numeric.encodeList c, by simp [run_encode, hc]⟩

theorem run_iff_derives {n : ℕ} (A : Original.Syntax n) :
    (∃ xs, run n xs = some (Numeric.formulaCode A)) ↔ PsCalculus.Derives PsCalculus.PsTheory A :=
  ⟨fun ⟨xs, h⟩ => run_derives xs A h, run_complete A⟩

theorem run_valid {n : ℕ} (xs : List ℕ) (A : Original.Syntax n)
    (h : run n xs = some (Numeric.formulaCode A)) : PsLogic.Valid A :=
  PsCalculus.derives_sound PsCalculus.psTheory_valid (run_derives xs A h)

/-- Packed transport without asserting the original decoder's canonicality checks. -/
def packedRun (n k : ℕ) : Option ℕ := (Numeric.unpackFields k).bind (run n)

theorem packedRun_pack (n : ℕ) (xs : List ℕ) :
    packedRun n (Numeric.packFields xs) = run n xs := by
  simp [packedRun, Numeric.unpackFields_pack]

theorem packedRun_encode {n : ℕ} (c : Certificate n) :
    packedRun n (Numeric.encode c) = (check c).map Numeric.formulaCode := by
  rw [Numeric.encode, packedRun_pack, run_encode]

theorem packedRun_derives {n : ℕ} (k : ℕ) (A : Original.Syntax n)
    (h : packedRun n k = some (Numeric.formulaCode A)) : PsCalculus.Derives PsCalculus.PsTheory A := by
  cases hx : Numeric.unpackFields k with
  | none => simp [packedRun, hx] at h
  | some xs => exact run_derives xs A (by simpa [packedRun, hx] using h)

theorem packedRun_iff_derives {n : ℕ} (A : Original.Syntax n) :
    (∃ k, packedRun n k = some (Numeric.formulaCode A)) ↔ PsCalculus.Derives PsCalculus.PsTheory A := by
  constructor
  · rintro ⟨k, h⟩; exact packedRun_derives k A h
  · intro h
    obtain ⟨c, hc⟩ := check_complete h
    exact ⟨Numeric.encode c, by simp [packedRun_encode, hc]⟩

theorem traverse_zero (n : ℕ) (xs : List ℕ) : traverse 0 n xs = none := rfl

theorem traverse_empty (fuel n : ℕ) : traverse fuel n [] = none := by
  cases fuel <;> rfl

theorem traverse_unknown (fuel n tag : ℕ) (xs : List ℕ) :
    traverse (fuel + 1) n ((tag + 4) :: xs) = none := by
  simp [traverse, step, dispatch]

theorem traverse_missing_arithmetic (fuel n : ℕ) : traverse (fuel + 1) n [0] = none := rfl

theorem traverse_missing_logical (fuel n : ℕ) : traverse (fuel + 1) n [1] = none := rfl

theorem traverse_missing_mp (fuel n a : ℕ) : traverse (fuel + 1) n [2, a] = none := rfl

theorem traverse_missing_ug (fuel n : ℕ) : traverse (fuel + 1) n [3] = none := by
  simp [traverse, step, dispatch, traverse_empty, ugBranch]

theorem run_empty (n : ℕ) : run n [] = none := rfl

theorem finish_leftover (k x : ℕ) (xs : List ℕ) : finish (some (k, x :: xs)) = none := rfl

/-- A parsed but invalid P8 leaf is rejected by the fused traversal. -/
theorem rejected_certificate {n : ℕ} (c : Certificate n) (hc : check c = none)
    (fuel : ℕ) (rest : List ℕ) (hf : nodes c ≤ fuel) :
    traverse fuel n (Numeric.encodeList c ++ rest) = none := by
  simp [traverse_encode c fuel rest hf, hc]

theorem run_reflexivity (n : ℕ) :
    run n (Numeric.encodeList (reflexivityCertificate n)) =
      some (Numeric.formulaCode (PsCalculus.expand (reflexivityFormula n))) := by
  rw [run_encode]
  rfl

theorem run_closed_reflexivity :
    run 0 (Numeric.encodeList (reflexivityCertificate 0)) =
      some (Numeric.formulaCode (PsCalculus.expand (reflexivityFormula 0))) := run_reflexivity 0

theorem run_mp_example (n : ℕ) :
    run n (Numeric.encodeList (mpExample n)) =
      some (Numeric.formulaCode (PsCalculus.expand (.imp (reflexivityFormula n) (reflexivityFormula n)))) := by
  rw [run_encode]
  rfl

theorem run_nested_generalization (n : ℕ) :
    run n (Numeric.encodeList (Certificate.ug (Certificate.ug (reflexivityCertificate (n + 1 + 1))))) =
      some (Numeric.formulaCode (.all (.all (PsCalculus.expand (reflexivityFormula (n + 1 + 1)))))) := by
  rw [run_encode]
  rfl

theorem run_rejects_vacuous_p8 (n : ℕ) :
    run n (Numeric.encodeList (Certificate.arithmetic (n := n) (.p8 0 (.eq .zero .zero)))) = none := by
  rw [run_encode]
  rfl

theorem run_rejects_invalid_ug (n : ℕ) :
    run n (Numeric.encodeList (Certificate.ug (n := n) (Certificate.arithmetic (.p8 0 (.eq .zero .zero))))) = none := by
  rw [run_encode]
  rfl

theorem run_rejects_invalid_mp (n : ℕ) :
    run n (Numeric.encodeList (Certificate.mp (reflexivityFormula n) (reflexivityFormula n)
      (reflexivityCertificate n) (reflexivityCertificate n))) = none := by
  rw [run_encode]
  rfl

end Traversal
end PsCertificates
end YuTong.Presburger
