import Septic.SurfaceTriples

/-! Записка 23, §7. Из коллинеарности образов в системе 14b
к условию на разбиения через один минор размера два. -/
namespace Septic.SurfaceCubics
open Lean.Grind
variable {P F : Type} [Field F]

def pair (x : P → F) (a b c d : P) := (x a-x b)*(x c-x d)
def inc (x y : P → F) (a : P) (l : F × F) := y a = l.1*x a+l.2
def Mixed (x y z : P → F) (u v : F) :=
  ∀ a b c d e f, [a,b,c,d,e,f].Nodup →
    pair z a b c d*(z e-z f) =
      u*(pair x a b c d*(x e-x f))+v*(pair y a b c d*(y e-y f))

variable {x y z : P → F} {u v : F}

theorem distinct {a b : P} (hx : ∀ i j, x i = x j → i = j) (hab : a ≠ b) :
    x a-x b ≠ 0 := by
  intro he
  exact hab (hx a b (by grind))

theorem unique (hx : ∀ i j, x i = x j → i = j) : UniqueLine (inc x y) := by
  intro i j l m hij ha hb hc hd
  unfold inc at *
  have he : (x i-x j)*(l.1-m.1) = 0 := by grind
  have hn := (Field.of_mul_eq_zero he).resolve_left (distinct hx hij)
  exact Prod.ext (by grind) (by grind)

theorem cross_diff {a b c d : P} {l : F × F}
    (hx : ∀ i j, x i = x j → i = j) (hy : ∀ i j, y i = y j → i = j)
    (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b)
    (ha : inc x y a l) (hb : inc x y b l) (hc : inc x y c l) (hd : ¬ inc x y d l) :
    pair x a b c d*pair y a c b d-pair x a c b d*pair y a b c d ≠ 0 := by
  unfold inc at *
  have hm : l.1 ≠ 0 := by
    intro he
    exact hab (hy a b (by rw [ha,hb,he]; grind))
  have hz : l.1*x d+l.2-y d ≠ 0 := fun he => hd (by grind)
  have heq : pair x a b c d*pair y a c b d-pair x a c b d*pair y a b c d =
      l.1*(x a-x b)*(x a-x c)*(x c-x b)*(l.1*x d+l.2-y d) := by
    unfold pair
    rw [ha,hb,hc]
    clear ha hb hc hd hm hx hy hz
    grind
  rw [heq]
  intro he
  have h₁ := (Field.of_mul_eq_zero he).resolve_right hz
  have h₂ := (Field.of_mul_eq_zero h₁).resolve_right (distinct hx hcb)
  have h₃ := (Field.of_mul_eq_zero h₂).resolve_right (distinct hx hac)
  exact (distinct hx hab) ((Field.of_mul_eq_zero h₃).resolve_left hm)

theorem minor (r s p q i j k l A B C D : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : A*C = u*(r*i)+v*(p*k)) (h₂ : A*D = u*(r*j)+v*(p*l))
    (h₃ : B*C = u*(s*i)+v*(q*k)) (h₄ : B*D = u*(s*j)+v*(q*l))
    (hne : r*q-s*p ≠ 0) : i*l-j*k = 0 := by
  have he : u*v*(r*q-s*p)*(i*l-j*k) = 0 := by
    calc
      _ = (u*(r*i)+v*(p*k))*(u*(s*j)+v*(q*l)) -
          (u*(r*j)+v*(p*l))*(u*(s*i)+v*(q*k)) := by clear h₁ h₂ h₃ h₄ hu hv hne; grind
      _ = 0 := by rw [← h₁,← h₂,← h₃,← h₄]; grind
  have hn : u*v ≠ 0 := fun h => hv ((Field.of_mul_eq_zero h).resolve_left hu)
  have hm : u*v*(r*q-s*p) ≠ 0 := fun h => hne ((Field.of_mul_eq_zero h).resolve_left hn)
  exact (Field.of_mul_eq_zero he).resolve_left hm

theorem affine_three {e f g : P} (hef : x e-x f ≠ 0)
    (he : (x e-x f)*(y e-y g)-(x e-x g)*(y e-y f) = 0) :
    ∃ l, inc x y e l ∧ inc x y f l ∧ inc x y g l := by
  let m := (x e-x f)⁻¹*(y e-y f)
  have hm : (x e-x f)*m = y e-y f := by
    unfold m
    rw [← Semiring.mul_assoc,show (x e-x f)*(x e-x f)⁻¹ = 1 by grind]
    grind
  have hg : (x e-x f)*((x e-x g)*m-(y e-y g)) = 0 := by
    calc
      _ = (x e-x g)*((x e-x f)*m)-(x e-x f)*(y e-y g) := by clear he hm hef; grind
      _ = 0 := by rw [hm]; grind
  have hn := (Field.of_mul_eq_zero hg).resolve_left hef
  refine ⟨(m,y e-m*x e),?_,?_,?_⟩ <;> simp only [inc] <;> grind

theorem from_matrix (hx : ∀ i j, x i = x j → i = j)
    (hy : ∀ i j, y i = y j → i = j)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Mixed x y z u v) : Complement (inc x y) := by
  intro a b c d e f g l hh ha hb hc hd
  simp at hh
  have hn := cross_diff hx hy (by grind : a ≠ b) (by grind : a ≠ c) (by grind : c ≠ b)
    ha hb hc hd
  apply affine_three (distinct hx (by grind : e ≠ f))
  exact minor _ _ _ _ _ _ _ _ _ _ _ _ hu hv
    (h a b c d e f (by simp; grind)) (h a b c d e g (by simp; grind))
    (h a c b d e f (by simp; grind)) (h a c b d e g (by simp; grind)) hn

/-- Если на указанной четвёрке двойные отношения различны,
то на одной прямой лежат по меньшей мере шесть из семи пар. -/
theorem six_pairs (hx : ∀ i j, x i = x j → i = j)
    (hy : ∀ i j, y i = y j → i = j)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : Mixed x y z u v)
    {a b c d e f g : P} (hh : [a,b,c,d,e,f,g].Nodup)
    (hn : pair x a b c d*pair y a c b d-pair x a c b d*pair y a b c d ≠ 0) :
    ∃ l, inc x y e l ∧ inc x y f l ∧ inc x y g l ∧
      ((inc x y a l ∧ inc x y b l ∧ inc x y c l) ∨
       (inc x y a l ∧ inc x y b l ∧ inc x y d l) ∨
       (inc x y a l ∧ inc x y c l ∧ inc x y d l) ∨
       (inc x y b l ∧ inc x y c l ∧ inc x y d l)) := by
  simp at hh
  have heq := minor _ _ _ _ _ _ _ _ _ _ _ _ hu hv
    (h a b c d e f (by simp; grind)) (h a b c d e g (by simp; grind))
    (h a c b d e f (by simp; grind)) (h a c b d e g (by simp; grind)) hn
  obtain ⟨l,he,hf,hg⟩ := affine_three (distinct hx (by grind : e ≠ f)) heq
  have step {i j k r : P} (hs : [e,f,g,i,j,k,r].Nodup) (hi : ¬ inc x y i l) :
      inc x y j l ∧ inc x y k l ∧ inc x y r l := by
    have H : Complement (inc x y) := from_matrix hx hy hu hv h
    refine ⟨at_most_one (unique hx) H hs he hf hg hi,?_,?_⟩
    · exact at_most_one (unique hx) H
        (show [e,f,g,i,k,j,r].Nodup by simp at hs ⊢; grind) he hf hg hi
    · exact at_most_one (unique hx) H
        (show [e,f,g,i,r,j,k].Nodup by simp at hs ⊢; grind) he hf hg hi
  refine ⟨l,he,hf,hg,?_⟩
  by_cases ha : inc x y a l
  · by_cases hb : inc x y b l
    · by_cases hc : inc x y c l
      · exact Or.inl ⟨ha,hb,hc⟩
      exact Or.inr (Or.inl (step (by simp; grind) hc))
    exact Or.inr (Or.inr (Or.inl (step (by simp; grind) hb)))
  exact Or.inr (Or.inr (Or.inr (step (by simp; grind) ha)))

end Septic.SurfaceCubics
