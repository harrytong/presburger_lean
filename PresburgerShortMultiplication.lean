module

public import PresburgerMachineModel

/-! Short multiplication and remainder formulas for the lower-bound construction.
The helper bounds its first factor alone. This lets a remainder witness use an
arbitrarily large quotient. The universal selector shares one recursive formula
among four digit products. All lengths use the project's unary-index token word. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace YuTong.Presburger.Complexity.ShortMultiplication

def radix (k : Nat) : Nat := 2 ^ (2 ^ k)

def Product (k x y z : Nat) : Prop := x < radix k ∧ x * y = z

theorem radix_positive (k : Nat) : 0 < radix k := by
  unfold radix
  positivity

theorem radix_step (k : Nat) : radix (k+1) = radix k * radix k := by
  unfold radix
  rw [pow_succ (2 : Nat) k, pow_mul, pow_two]

def Selected (P : Nat → Nat → Nat → Prop) (h b c u v w t y : Nat) : Prop :=
  ∀ i j l : Nat, ((i=h ∧ j=b ∧ l=u) ∨ (i=b ∧ j=y ∧ l=v) ∨
    (i=c ∧ j=y ∧ l=w) ∨ (i=h ∧ j=v ∧ l=t)) → P i j l

theorem selected_iff (P : Nat → Nat → Nat → Prop) (h b c u v w t y : Nat) :
    Selected P h b c u v w t y ↔ P h b u ∧ P b y v ∧ P c y w ∧ P h v t := by
  constructor
  · intro H
    exact ⟨H _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩),
      H _ _ _ (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),
      H _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),
      H _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))⟩
  · rintro ⟨hu,hv,hw,ht⟩ i j l H
    rcases H with H | H | H | H <;> rcases H with ⟨rfl,rfl,rfl⟩ <;> assumption

theorem digit_bound (B h b c : Nat) (hh : h<B) (hb : b<B) (hc : c<B) :
    h*b+b+c < B*B := by
  have h₁ := Nat.mul_le_mul_right b (show h+1 ≤ B by omega)
  have h₂ := Nat.mul_le_mul_left B (show b+1 ≤ B by omega)
  rw [Nat.add_mul, one_mul] at h₁
  rw [Nat.mul_add, mul_one] at h₂
  omega

theorem split_product (k x y z : Nat) :
    (∃ h b c u v w t : Nat, x = u+b+c ∧ z = t+v+w ∧
      Selected (Product k) h b c u v w t y) ↔ Product (k+1) x y z := by
  simp only [selected_iff, Product, radix_step]
  constructor
  · rintro ⟨h,b,c,u,v,w,t,hx,hz,⟨hh,rfl⟩,⟨hb,rfl⟩,⟨hc,rfl⟩,⟨_,rfl⟩⟩
    rw [hx,hz]
    exact ⟨digit_bound _ _ _ _ hh hb hc, by ring⟩
  · rintro ⟨hx,rfl⟩
    let B := radix k
    let h := B-1
    let b := x/B
    let c := x%B
    have hB : 0 < B := radix_positive k
    have hh : h+1=B := by dsimp [h]; omega
    have hd : c+B*b=x := Nat.mod_add_div x B
    have hb : b<B := by
      by_contra! H
      have hle := Nat.mul_le_mul_left B H
      change x < B*B at hx
      omega
    have hc : c<B := Nat.mod_lt x hB
    have hrec : x = h*b+b+c := by
      have H : B*b=(h+1)*b := congrArg (fun a : Nat => a*b) hh.symm
      rw [Nat.add_mul,one_mul] at H
      omega
    refine ⟨h,b,c,h*b,b*y,c*y,h*(b*y),hrec,?_,⟨?_,rfl⟩,⟨hb,rfl⟩,⟨hc,rfl⟩,⟨?_,rfl⟩⟩
    · calc
        x*y = (h*b+b+c)*y := congrArg (fun a : Nat => a*y) hrec
        _ = _ := by ring
    all_goals
      change h < B
      omega

def slot {s : Nat} (i : Nat) (hi : i < s := by omega) : Term s := .var ⟨i,hi⟩

def triple {s : Nat} (i j l a b c : Term s) : Original.Syntax s :=
  .conj (.eq i a) (.conj (.eq j b) (.eq l c))

def base (n : Nat) : Original.Syntax (n+3) :=
  .disj (.conj (.eq (slot 2) .zero) (.eq (slot 0) .zero))
    (.conj (.eq (slot 2) (.succ .zero)) (.eq (slot 0) (slot 1)))

/-- Under the three selector binders the four triples stand for
(h,b,u), (b,y,v), (c,y,w), and (h,v,t). -/
def guard (n : Nat) : Original.Syntax (n+13) :=
  let isTriple := triple (slot (s:=n+13) 2) (slot 1) (slot 0)
  .disj (isTriple (slot 9) (slot 8) (slot 6))
    (.disj (isTriple (slot 8) (slot 11) (slot 5))
      (.disj (isTriple (slot 7) (slot 11) (slot 4))
        (isTriple (slot 9) (slot 5) (slot 3))))

def layer (n : Nat) (child : Original.Syntax ((n+10)+3)) : Original.Syntax (n+3) :=
  let digits : Original.Syntax (n+10) :=
    .eq (slot 9) (.add (.add (slot 3) (slot 5)) (slot 4))
  let outputEq : Original.Syntax (n+10) :=
    .eq (slot 7) (.add (.add (slot 0) (slot 2)) (slot 1))
  let calls : Original.Syntax (n+10) := .all (.all (.all (.imp (guard n) child)))
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.conj digits (.conj outputEq calls))))))))

def productFormula : (k n : Nat) → Original.Syntax (n+3)
  | 0,n => base n
  | k+1,n => layer n (productFormula k (n+10))

theorem base_correct (x y z : Nat) :
    ((x=0 ∧ z=0) ∨ (x=1 ∧ z=y)) ↔ Product 0 x y z := by
  change _ ↔ x < 2 ∧ x*y=z
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num
  · rintro ⟨hx,rfl⟩
    rcases (show x=0 ∨ x=1 by omega) with rfl | rfl <;> simp

theorem product_correct (k n : Nat) (ρ : Env n) (x y z : Nat) :
    Original.eval (productFormula k n) (push z (push y (push x ρ))) ↔ Product k x y z := by
  induction k generalizing n x y z with
  | zero => exact base_correct x y z
  | succ k ih =>
    simp only [productFormula, layer, guard, triple, Original.eval, ih]
    exact split_product k x y z

theorem layer_length (n : Nat) (child : Original.Syntax ((n+10)+3)) :
    (Encoding.encodeFormula (layer n child)).length = (Encoding.encodeFormula child).length + 235 := by
  simp [layer, guard, triple, slot, Encoding.encodeFormula, Encoding.encodeTerm,
    TapeMachine.index_length, List.length_append]; omega

theorem product_length (k n : Nat) :
    (Encoding.encodeFormula (productFormula k n)).length = 235*k+26 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [productFormula,layer_length,ih,Nat.mul_succ]

/-- Arguments are written in the scope under the three new binders. -/
def call (k s : Nat) (a b c : Term (s+3)) : Original.Syntax s :=
  .ex (.ex (.ex (.conj (triple (slot 2) (slot 1) (slot 0) a b c) (productFormula k s))))

theorem bind_triple (P : Nat → Nat → Nat → Prop) (a b c : Nat) :
    (∃ i j l : Nat, (i=a ∧ j=b ∧ l=c) ∧ P i j l) ↔ P a b c := by
  constructor
  · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,H⟩
    exact H
  · intro H
    exact ⟨a,b,c,⟨rfl,rfl,rfl⟩,H⟩

def boundedFormula (k n : Nat) : Original.Syntax (n+3) :=
  .conj (productFormula k n)
    (.conj (call k (n+3) (slot 4) .zero .zero)
      (call k (n+3) (slot 3) .zero .zero))

theorem bounded_correct (k n : Nat) (ρ : Env n) (x y z : Nat) :
    Original.eval (boundedFormula k n) (push z (push y (push x ρ))) ↔ Mn k x y z := by
  simp only [boundedFormula,call,triple,Original.eval,product_correct]
  change (Product k x y z ∧
    (∃ i j l : Nat, (i=y ∧ j=0 ∧ l=0) ∧ Product k i j l) ∧
    (∃ i j l : Nat, (i=z ∧ j=0 ∧ l=0) ∧ Product k i j l)) ↔ _
  simp only [bind_triple]
  simp [Product,radix,Mn,and_assoc,and_left_comm,and_comm]

def remainderFormula (k n : Nat) : Original.Syntax (n+3) :=
  let ltGuard : Original.Syntax (n+5) :=
    .ex (.eq (.add (slot 3) (.succ (slot 0))) (slot 4))
  .ex (.ex (.conj (.eq (slot 4) (.add (slot 0) (slot 2)))
    (.conj ltGuard (call k (n+5) (slot 6) (slot 4) (slot 3)))))

theorem remainder_correct (k n : Nat) (ρ : Env n) (x y z : Nat) :
    Original.eval (remainderFormula k n) (push z (push y (push x ρ))) ↔ Rn k x y z := by
  simp only [remainderFormula,call,triple,Original.eval,product_correct]
  change (∃ q p : Nat, x=p+z ∧ (∃ d : Nat, z+(d+1)=y) ∧
    (∃ i j l : Nat, (i=y ∧ j=q ∧ l=p) ∧ Product k i j l)) ↔ _
  simp only [bind_triple]
  simp only [Product,radix,Rn]
  constructor
  · rintro ⟨q,p,hx,⟨d,hd⟩,hy,hp⟩
    have hz : z<y := by omega
    refine ⟨hy,hz,?_⟩
    rw [hx,← hp]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hz]
  · rintro ⟨hy,hz,hm⟩
    refine ⟨x/y,y*(x/y),?_,⟨y-z-1,by omega⟩,hy,rfl⟩
    have H := Nat.mod_add_div x y
    omega

theorem call_length (k s : Nat) (a b c : Term (s+3)) :
    (Encoding.encodeFormula (call k s a b c)).length =
      (Encoding.encodeFormula (productFormula k s)).length +
      (Encoding.encodeTerm a).length + (Encoding.encodeTerm b).length + (Encoding.encodeTerm c).length + 18 := by
  simp [call,triple,slot,Encoding.encodeFormula,Encoding.encodeTerm,
    TapeMachine.index_length,List.length_append]; omega

theorem bounded_length (k n : Nat) :
    (Encoding.encodeFormula (boundedFormula k n)).length = 705*k+131 := by
  simp [boundedFormula,Encoding.encodeFormula,call_length,product_length,slot,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]; omega

theorem remainder_length (k n : Nat) :
    (Encoding.encodeFormula (remainderFormula k n)).length = 235*k+98 := by
  simp [remainderFormula,Encoding.encodeFormula,call_length,product_length,slot,
    Encoding.encodeTerm,TapeMachine.index_length,List.length_append]; omega

end YuTong.Presburger.Complexity.ShortMultiplication
