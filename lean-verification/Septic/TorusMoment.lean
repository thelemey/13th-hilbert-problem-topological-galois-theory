import Septic.TorusBalance

/-! Записка 57. §4. Ненулевой нормирующий множитель. Дифференцирование суммы квадратов на независимых корнях. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

theorem matched.moment_derivative (hm : matched π a)
    (D : Derivation k Ω Ω) (i : Label) (hd : ∀ j, D (x j) = if j = i then 1 else 0) :
    D (moment (differences x a)) = 4 * differences x a i := by
  let w := differences x a
  have he (j) : a j = i ↔ j = a i := by
    constructor
    · intro h
      rw [← h,hm.1]
    intro h
    rw [h,hm.1]
  have hw (j) : D (w j) = (if j = i then 1 else 0) - (if j = a i then 1 else 0) := by
    rw [show w j = x j - x (a j) from rfl,map_sub,hd,hd]
    simp only [he]
  have hh (j) : D (w j ^ 2) = (if j = i then 2*w j else 0) -
      (if j = a i then 2*w j else 0) := by
    rw [pow_two,Derivation.leibniz,smul_eq_mul,hw]
    split_ifs <;> ring
  change D (moment w) = 4 * w i
  simp only [moment,map_sum,hh,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [show w (a i) = -w i from hm.opposite x i]
  ring

theorem matched.moment_ne [CharZero Ω] (hm : matched π a) (hi : AlgebraicIndependent k x) :
    moment (differences x a) ≠ 0 := by
  obtain ⟨D,hD⟩ := coordinates_of_independent hi
  intro hn
  have hz (i) : differences x a i = 0 := by
    have hh := hm.moment_derivative (D i) i (fun j => hD j i)
    rw [hn,map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)
  exact (by decide : (0:Label) ≠ 1) (hm.injective hi ((hz 0).trans (hz 1).symm))

theorem matched.balance_injective [CharZero Ω] (hm : matched π a)
    (hi : AlgebraicIndependent k x) : Function.Injective (balance (differences x a)) := by
  have hn := div_ne_zero (pow_ne_zero 10 (hm.moment_ne hi)) (delta_ne_zero (hm.injective hi))
  exact fun _ _ h => hm.injective hi (mul_left_cancel₀ hn h)

end Septic.Torus
