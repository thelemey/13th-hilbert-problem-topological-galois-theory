import Septic.QuarticMotionSplitting
import Septic.Wedge

/-! Записка 62. §6. Действие автоморфизмов, дифференцирований и транспозиций внутри блоков. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

theorem average_action (q y : Label → M) (φ : M ≃ₐ[k] M) (t : Blocks q) :
    means q (φ ∘ y) t = φ (means q y t) := by
  simp [means,map_sum]

omit [Field M] in
theorem swap_preserves (h : q i = q j) (l : Label) : q (swap i j l) = q l := by
  by_cases hi : l = i
  · rw [hi,swap_apply_left,h]
  by_cases hj : l = j
  · rw [hj,swap_apply_right,h]
  rw [swap_apply_of_ne_of_ne hi hj]

theorem average_swap (h : q i = q j) (y : Label → M) (t : Blocks q) :
    means q (y ∘ swap i j) t = means q y t := by
  change (∑ l ∈ members q t, y (swap i j l)) / _ = (∑ l ∈ members q t, y l) / _
  congr 1
  apply sum_equiv (swap i j)
  · intro l
    simp [members,swap_preserves h]
  intro l _
  rfl

variable [CharZero M]

theorem average_deriv (q y : Label → M) (D : Derivation k M M) (t : Blocks q) :
    means q (D ∘ y) t = D (means q y t) := by
  have he : means q y t * ((members q t).card : M) = ∑ l ∈ members q t, y l :=
    div_mul_cancel₀ _ (members_ne q t)
  have hh := congrArg D he
  rw [D.leibniz,← map_natCast (algebraMap k M),D.map_algebraMap,map_natCast,smul_zero,
    zero_add,smul_eq_mul,map_sum] at hh
  apply (div_eq_iff (members_ne q t)).mpr
  rw [mul_comm]
  exact hh.symm

theorem average_one (q : Label → M) : means q 1 = 1 :=
  means_repeat q 1

end Septic.QuarticMotion
