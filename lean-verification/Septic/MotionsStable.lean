import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! Записка 61. §§3–5. Множества многочленов, на которых после снятия общего множителя дифференцирование не имеет полюса. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {H : M[X] →+ M[X]} {s t : Set M[X]} {N : M[X]}

def Leibniz (H : M[X] →+ M[X]) : Prop :=
  ∀ x y, H (x*y) = H x * y + x * H y

def Stable (H : M[X] →+ M[X]) (R L : M[X]) (s : Set M[X]) : Prop :=
  ∀ x ∈ s, ∃ y ∈ s, H x = L*x + R*y

inductive Products (s t : Set M[X]) : M[X] → Prop
  | mul {x y} : x ∈ s → y ∈ t → Products s t (x*y)
  | add {x y} : Products s t x → Products s t y → Products s t (x+y)

theorem Stable.products (hs : Stable H R L s) (ht : Stable H R N t) (h : Leibniz H) :
    Stable H R (L+N) {x | Products s t x} := by
  intro x hx
  change Products s t x at hx
  induction hx with
  | @mul x y hx hy =>
    obtain ⟨a,ha,he⟩ := hs x hx
    obtain ⟨b,hb,hf⟩ := ht y hy
    refine ⟨a*y+x*b,Products.add (.mul ha hy) (.mul hx hb),?_⟩
    rw [h x y,he,hf]
    ring
  | @add x y _ _ hx hy =>
    obtain ⟨a,ha,he⟩ := hx
    obtain ⟨b,hb,hf⟩ := hy
    refine ⟨a+b,Products.add ha hb,?_⟩
    rw [map_add,he,hf]
    ring

theorem Stable.eigen (hP : H P = L*P) (hQ : H Q = L*Q) (R : M[X]) :
    Stable H R L {P,Q,0} := by
  rintro x (rfl|rfl|hx) <;> refine ⟨0,by simp,?_⟩
  · simpa only [mul_zero,add_zero] using hP
  · simpa only [mul_zero,add_zero] using hQ
  rw [Set.mem_singleton_iff.mp hx,map_zero,mul_zero,mul_zero,add_zero]

theorem common_weight (hc : IsCoprime P Q) (hh : H P * Q = P * H Q) :
    ∃ L, H P = L*P ∧ H Q = L*Q := by
  obtain ⟨a,b,he⟩ := hc
  refine ⟨a*H P+b*H Q,?_,?_⟩
  · calc
      H P = (a*P+b*Q)*H P := by rw [he,one_mul]
      _ = a*P*H P + b*(H P*Q) := by ring
      _ = _ := by rw [hh];ring
  calc
    H Q = (a*P+b*Q)*H Q := by rw [he,one_mul]
    _ = a*(P*H Q)+b*Q*H Q := by ring
    _ = _ := by rw [← hh];ring

end Septic.Motions
