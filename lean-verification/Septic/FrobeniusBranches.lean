import Septic.FrobeniusCritical
import Septic.NinetyZero
import Septic.NinetyMultiplicity

/-! Записка 54. §4. В характеристике 17 только слои 0 и 13 имеют кратные корни. В слое 13 все критические точки двойные. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {x a b s : R}

theorem thirteen_ne (R : Type) [Field R] [CharP R 17] : (13:R) ≠ 0 := by
  exact_mod_cast (show (↑(13:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff R 17];decide)

theorem zero_indices (R : Type) [Field R] [CharP R 17] :
    (poly (14:R) 0).rootMultiplicity 0 = 4 ∧
    (poly (14:R) 0).rootMultiplicity 1 = 2 ∧
    (poly (14:R) 0).rootMultiplicity 14 = 1 := by
  have hn : (14:R) ≠ 0 := by
    exact_mod_cast (show (↑(14:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff R 17];decide)
  have ho : (14:R) ≠ 1 := fun h => thirteen_ne R (by linear_combination h)
  simp [at_zero,hn,ho,hn.symm,ho.symm]

theorem critical_nonzero (hq : q 14 x = 0) : x ≠ 0 ∧ x - 1 ≠ 0 := by
  have hn := (at_critical hq).symm
  constructor
  · intro hx
    exact thirteen_ne R (hn.trans (zero_set.mpr (.inl hx)))
  · intro hx
    exact thirteen_ne R (hn.trans (zero_set.mpr (.inr (.inl (sub_eq_zero.mp hx)))))

theorem critical_order (hq : q 14 x = 0) : (poly 14 13).rootMultiplicity x = 2 := by
  have hd : 14*x-(6*14+5) ≠ 0 := by
    intro he
    have hh : (6353:R) = 0 := by
      unfold q at hq
      linear_combination (14*x-89)*he - 28*hq
    exact (show (6353:R) ≠ 0 by
      exact_mod_cast (show (↑(6353:ℕ) : R) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff R 17]; decide)) hh
  have hlow : 1 < (poly 14 13).rootMultiplicity x := by
    rw [one_lt_rootMultiplicity_iff_isRoot (poly_monic _ _).ne_zero,root_iff]
    refine ⟨at_critical hq,?_⟩
    rw [IsRoot,eval_derivative,velocity,hq,mul_zero]
  have hhi : ¬ 2 < (poly 14 13).rootMultiplicity x := by
    intro he
    have hh : (derivative (derivative (poly 14 13))).eval x = 0 :=
      isRoot_iterate_derivative_of_lt_rootMultiplicity he
    rw [second 14 13 hq] at hh
    obtain ⟨hx,ho⟩ := critical_nonzero hq
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) ho) hd hh
  omega

theorem nonzero_index (hs : s ≠ 0) (he : Ninety.f 14 x = s) :
    (poly 14 s).rootMultiplicity x = if q 14 x = 0 then 2 else 1 := by
  split_ifs with hq
  · rw [← he,at_critical hq,critical_order hq]
  have hn := (poly_monic 14 s).ne_zero
  have hl := (rootMultiplicity_pos hn).mpr (root_iff.mpr he)
  have hu : ¬ 1 < (poly 14 s).rootMultiplicity x := by
    intro hh
    have hv := ((one_lt_rootMultiplicity_iff_isRoot hn).mp hh).2
    rw [IsRoot,eval_derivative,velocity] at hv
    have hj : Ninety.f 14 x ≠ 0 := he.symm ▸ hs
    rw [Ne,zero_set] at hj
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (fun h => hj (.inl h)))
      (fun h => hj (.inr (.inl (sub_eq_zero.mp h))))) hq hv
  omega

end Septic.Frobenius
