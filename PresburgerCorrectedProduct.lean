module

public import PresburgerShortPrimes

/-! A bounded graph of ordinary multiplication in the original language.
A universal prefix check makes the range condition expressible without using
ordinary multiplication as an object-language operation. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct

def indexAt {s : Nat} (i : Nat) (h : i<s := by omega) : Fin s := ⟨i,h⟩

/-- Apply a three-variable formula to three variables of the ambient scope. -/
def plug {s : Nat} (F : Original.Syntax (s+3)) (i j l : Fin s) : Original.Syntax s :=
  .ex (.ex (.ex (.conj (triple (slot 2) (slot 1) (slot 0)
    (.var i.succ.succ.succ) (.var j.succ.succ.succ) (.var l.succ.succ.succ)) F)))

theorem plug_correct {s : Nat} (F : Original.Syntax (s+3)) (i j l : Fin s)
    (ρ : Env s) (P : Nat → Nat → Nat → Prop)
    (H : ∀ x y z, Original.eval F (push z (push y (push x ρ))) ↔ P x y z) :
    Original.eval (plug F i j l) ρ ↔ P (ρ i) (ρ j) (ρ l) := by
  simp only [plug,triple,Original.eval,H]
  exact bind_triple P (ρ i) (ρ j) (ρ l)

def remRef {s : Nat} (k : Nat) (i j l : Fin s) : Original.Syntax s :=
  plug (remainderFormula k s) i j l

def mulRef {s : Nat} (k : Nat) (i j l : Fin s) : Original.Syntax s :=
  plug (productFormula k s) i j l

theorem remRef_correct {s : Nat} (k : Nat) (i j l : Fin s) (ρ : Env s) :
    Original.eval (remRef k i j l) ρ ↔ Rn k (ρ i) (ρ j) (ρ l) :=
  plug_correct _ i j l ρ (Rn k) (remainder_correct k s ρ)

theorem mulRef_correct {s : Nat} (k : Nat) (i j l : Fin s) (ρ : Env s) :
    Original.eval (mulRef k i j l) ρ ↔ Product k (ρ i) (ρ j) (ρ l) :=
  plug_correct _ i j l ρ (Product k) (product_correct k s ρ)

def Residues (k x y z : Nat) : Prop := ∀ p : Nat, Pn k p → (x*y)%p=z%p

/-- r is x mod p, t is r*y, and s is the common residue of t and z. -/
def modularFormula (k n : Nat) : Original.Syntax (n+3) :=
  let body : Original.Syntax (n+7) :=
    .conj (remRef k (indexAt 6) (indexAt 3) (indexAt 2))
      (.conj (mulRef k (indexAt 2) (indexAt 5) (indexAt 1))
        (.conj (remRef k (indexAt 1) (indexAt 3) (indexAt 0))
          (remRef k (indexAt 4) (indexAt 3) (indexAt 0))))
  .all (.imp (primeFormula k (n+3)) (.ex (.ex (.ex body))))

theorem reduce_factor (x y p : Nat) : ((x%p)*y)%p=(x*y)%p := by
  calc
    ((x%p)*y)%p = ((x%p%p)*(y%p))%p := Nat.mul_mod _ _ _
    _ = ((x%p)*(y%p))%p := by rw [Nat.mod_mod]
    _ = (x*y)%p := (Nat.mul_mod _ _ _).symm

theorem witnesses_iff (k x y z p : Nat) (hp : Pn k p) :
    (∃ r t s : Nat, Rn k x p r ∧ Product k r y t ∧ Rn k t p s ∧ Rn k z p s) ↔
      (x*y)%p=z%p := by
  have hpos := hp.2.pos
  constructor
  · rintro ⟨r,t,s,hr,ht,hs,hz⟩
    calc
      (x*y)%p = ((x%p)*y)%p := (reduce_factor x y p).symm
      _ = (r*y)%p := by rw [hr.2.2]
      _ = t%p := by rw [ht.2]
      _ = s := hs.2.2
      _ = z%p := hz.2.2.symm
  · intro h
    have hr := Nat.mod_lt x hpos
    refine ⟨x%p,(x%p)*y,z%p,⟨hp.1,hr,rfl⟩,⟨lt_trans hr hp.1,rfl⟩,
      ⟨hp.1,Nat.mod_lt z hpos,(reduce_factor x y p).trans h⟩,
      ⟨hp.1,Nat.mod_lt z hpos,rfl⟩⟩

theorem modular_correct (k n : Nat) (ρ : Env n) (x y z : Nat) :
    Original.eval (modularFormula k n) (push z (push y (push x ρ))) ↔ Residues k x y z := by
  simp only [modularFormula,Original.eval,prime_correct,remRef_correct,mulRef_correct]
  change (∀ p : Nat, Pn k p → ∃ r t s : Nat, Rn k x p r ∧ Product k r y t ∧
    Rn k t p s ∧ Rn k z p s) ↔ Residues k x y z
  constructor
  · exact fun H p hp => (witnesses_iff k x y z p hp).mp (H p hp)
  · exact fun H p hp => (witnesses_iff k x y z p hp).mpr (H p hp)

def modularRef {s : Nat} (k : Nat) (i j l : Fin s) : Original.Syntax s :=
  plug (modularFormula k s) i j l

theorem modularRef_correct {s : Nat} (k : Nat) (i j l : Fin s) (ρ : Env s) :
    Original.eval (modularRef k i j l) ρ ↔ Residues k (ρ i) (ρ j) (ρ l) :=
  plug_correct _ i j l ρ (Residues k) (modular_correct k s ρ)

/-- Each prefix has a representative below g. At a proper prefix, the next
addition must still fit; at the terminal prefix the representative must be z. -/
def PrefixCheck (k g x y z : Nat) : Prop :=
  ∀ i : Nat, i≤x → ∃ a : Nat, a<g ∧ Residues k i y a ∧
    (i=x → a=z) ∧ (i<x → a+y<g)

theorem prefix_iff (k g x y z : Nat) (hg : Gn k g) :
    PrefixCheck k g x y z ↔ x*y<g ∧ x*y=z := by
  constructor
  · intro H
    have hfit (i : Nat) : i≤x → i*y<g := by
      induction i with
      | zero => intro _; simpa only [Nat.zero_mul] using hg.1
      | succ i ih =>
        intro hi
        have hlt : i<x := by omega
        obtain ⟨a,ha,hr,_,hnext⟩ := H i (Nat.le_of_lt hlt)
        have he := (residues_separate k g (i*y) a hg (ih (Nat.le_of_lt hlt)) ha).mp hr
        have h := hnext hlt
        rw [← he] at h
        simpa only [Nat.succ_mul] using h
    have hx := hfit x (Nat.le_refl x)
    obtain ⟨a,ha,hr,hfinal,_⟩ := H x (Nat.le_refl x)
    exact ⟨hx,((residues_separate k g (x*y) a hg hx ha).mp hr).trans (hfinal rfl)⟩
  · rintro ⟨hx,hz⟩ i hi
    refine ⟨i*y,lt_of_le_of_lt (Nat.mul_le_mul_right y hi) hx,?_,?_,?_⟩
    · exact fun _ _ => rfl
    · rintro rfl
      exact hz
    · intro hlt
      have h := lt_of_le_of_lt (Nat.mul_le_mul_right y (show i+1≤x by omega)) hx
      change i.succ*y<g at h
      simpa only [Nat.succ_mul] using h

def prefixFormula (k n : Nat) : Original.Syntax (n+4) :=
  let test : Original.Syntax (n+6) :=
    .conj (Original.less (slot 0) (slot 2))
      (.conj (modularRef k (indexAt 1) (indexAt 4) (indexAt 0))
        (.conj (.imp (.eq (slot 1) (slot 5)) (.eq (slot 0) (slot 3)))
          (.imp (Original.less (slot 1) (slot 5))
            (Original.less (.add (slot 0) (slot 4)) (slot 2)))))
  .all (.imp (.neg (Original.less (slot 4) (slot 0))) (.ex test))

theorem prefix_correct (k n : Nat) (ρ : Env n) (x y z g : Nat) :
    Original.eval (prefixFormula k n) (push g (push z (push y (push x ρ)))) ↔
      PrefixCheck k g x y z := by
  simp only [prefixFormula,Original.eval,Original.less_correct,modularRef_correct,not_lt]; rfl

def formula (k n : Nat) : Original.Syntax (n+3) :=
  .ex (.conj (leastFormula k (n+3))
    (.conj (Original.less (slot 3) (slot 0))
      (.conj (Original.less (slot 2) (slot 0)) (prefixFormula k n))))

theorem formula_correct (k n : Nat) (ρ : Env n) (x y z : Nat) :
    Original.eval (formula k n) (push z (push y (push x ρ))) ↔
      x<primeLCM (radix k) ∧ y<primeLCM (radix k) ∧ z<primeLCM (radix k) ∧ x*y=z := by
  simp only [formula,Original.eval,Original.less_correct,least_correct,prefix_correct]
  change (∃ g : Nat, Gn k g ∧ x<g ∧ y<g ∧ PrefixCheck k g x y z) ↔ _
  constructor
  · rintro ⟨g,hg,hx,hy,H⟩
    obtain ⟨hfit,he⟩ := (prefix_iff k g x y z hg).mp H
    have hv := (least_value k g).mp hg
    rw [← hv]
    exact ⟨hx,hy,he ▸ hfit,he⟩
  · rintro ⟨hx,hy,hz,he⟩
    have hg := (least_value k (primeLCM (radix k))).mpr rfl
    exact ⟨_,hg,hx,hy,(prefix_iff _ _ _ _ _ hg).mpr ⟨he.symm ▸ hz,he⟩⟩

theorem wrap_rejected (n : Nat) (ρ : Env n) :
    ¬ Original.eval (formula 1 n) (push 0 (push 3 (push 2 ρ))) := by
  intro H
  have hh := ((formula_correct 1 n ρ 2 3 0).mp H).2.2.2
  omega

theorem plug_length {s : Nat} (F : Original.Syntax (s+3)) (i j l : Fin s) :
    (Encoding.encodeFormula (plug F i j l)).length =
      (Encoding.encodeFormula F).length+i.val+j.val+l.val+33 := by
  simp [plug,triple,slot,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,Fin.val_succ,List.length_append]; omega

theorem modular_length (k n : Nat) :
    (Encoding.encodeFormula (modularFormula k n)).length = 1410*k+632 := by
  simp [modularFormula,Encoding.encodeFormula,prime_length,remRef,mulRef,plug_length,
    remainder_length,product_length,indexAt,List.length_append]; omega

theorem prefix_length (k n : Nat) :
    (Encoding.encodeFormula (prefixFormula k n)).length = 1410*k+768 := by
  have hmod : 2 % (n + 4 + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [prefixFormula,Encoding.encodeFormula,modularRef,plug_length,modular_length,
    Original.less,Original.liftTerm,Term.rename,slot,indexAt,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]
  omega

theorem formula_length (k n : Nat) :
    (Encoding.encodeFormula (formula k n)).length = 2820*k+1242 := by
  simp [formula,Encoding.encodeFormula,least_length,prefix_length,Original.less,
    Original.liftTerm,Term.rename,slot,Encoding.encodeTerm,TapeMachine.index_length,
    List.length_append]; omega

theorem two_by_two (n : Nat) (ρ : Env n) :
    Original.eval (formula 1 n) (push 4 (push 2 (push 2 ρ))) :=
  (formula_correct 1 n ρ 2 2 4).mpr (by decide)

/-- The bare existential closure displayed in the essay always has a zero witness. -/
def closure (k : Nat) : Original.Syntax 0 := .ex (.ex (.ex (formula k 0)))

theorem closure_true (k : Nat) : Original.eval (closure k) emptyEnv := by
  have h := primeLCM_pos (radix k)
  exact ⟨0,0,0,(formula_correct k 0 emptyEnv 0 0 0).mpr ⟨h,h,h,rfl⟩⟩

theorem closure_input_length (k : Nat) :
    TapeMachine.model.length (Original.toCore (closure k)) = 2820*k+1245 := by
  rw [TapeMachine.original_length]
  simp [closure,Encoding.encodeFormula,formula_length]

end YuTong.Presburger.Complexity.ShortMultiplication.ShortPrimes.CorrectedProduct
