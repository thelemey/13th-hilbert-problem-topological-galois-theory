import Septic.TorusMatching
import Septic.TorusWeight

/-! Записка 57. §4. Попарные разности с противоположными знаками, включая нечётную степень. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {G : Type} [Group G] {π : G →* Equiv.Perm (Fin n)} {a : Fin n → Fin n}

def differences (x : Fin n → Ω) (a : Fin n → Fin n) (i : Fin n) : Ω := x i - x (a i)

theorem matched.opposite (h : matched π a) (x : Fin n → Ω) (i : Fin n) :
    differences x a (a i) = -differences x a i := by
  rw [differences,differences,h.1,neg_sub]

theorem matched.equivariant (h : matched π a) (g : G) (f : Ω →+* Ω)
    (hf : ∀ i, f (x i) = x (π g i)) (i) :
    f (differences x a i) = differences x a (π g i) := by
  rw [differences,differences,map_sub,hf,hf,h.2.1]

theorem matched.injective [CharZero Ω] (h : matched π a) (hi : AlgebraicIndependent k x) :
    Function.Injective (differences x a) := by
  obtain ⟨d,hd⟩ := coordinates_of_independent hi
  intro i j he
  by_cases hf : a i = i
  · have hh : x j = x (a j) := by
      unfold differences at he
      rw [hf,sub_self] at he
      exact sub_eq_zero.mp he.symm
    exact h.2.2 i j hf (hi.injective hh.symm)
  by_contra hn
  have hh := congrArg (d i) he
  by_cases hj : a j = i <;>
    norm_num [differences,hd,hf,Ne.symm hn,hj] at hh

end Septic.Torus
