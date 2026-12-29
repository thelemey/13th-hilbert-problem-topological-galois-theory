import Septic.HasseDifferentialCoordinates

/-! Записка 55. §4. Дивизор формы dt/Δ. Порядок нуль над каждой конечной точкой и 19 над бесконечностью. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
open KaehlerDifferential
open scoped KaehlerDifferential
variable [CharP M 17] {w : Place k M}
open Ninety

namespace Interpolation

include m

omit [CharP M 17] in
theorem vandermonde_pole (hv : 1 < w.val t) : placeOrder w.val (delta z) = -21 := by
  obtain ⟨_,ho,u,hu,_,hi⟩ := m.infinite hv
  have he (i j : Label) (hj : i < j) : placeOrder w.val (z j - z i) = -1 := by
    have hh := (value_equal hu j i).not.mpr (hi.ne hj.ne')
    have hl := w.val.map_sub_le (finite_value (hu j)) (finite_value (hu i))
    have hz := order_of_unit w.val (le_antisymm hl (not_lt.mp hh))
    rw [← sub_div,order_div _ (sub_ne_zero.mpr (m.roots.inj.ne hj.ne')) (show t ≠ 0 by rintro rfl;exact m.trans isAlgebraic_zero)] at hz
    omega
  have hn (i j : Label) (hj : j ∈ Ioi i) : z j - z i ≠ 0 :=
    sub_ne_zero.mpr (m.roots.inj.ne (mem_Ioi.mp hj).ne')
  rw [delta,Matrix.det_vandermonde,order_product _ _ (fun i _ => prod_ne_zero_iff.mpr (hn i))]
  have hh (i : Label) : placeOrder w.val (∏ j ∈ Ioi i, (z j-z i)) = -(Bound i : ℤ) := by
    rw [order_product _ _ (hn i),sum_congr rfl (fun j hj => he i j (mem_Ioi.mp hj))]
    simp [Bound]
  simp only [hh,sum_neg_distrib,← Nat.cast_sum,total,Nat.cast_ofNat]

theorem dt_divisor {D : Derivation k M M} (hD : D ≠ 0) (w : Place k M) :
    placeOrder w.val (D t / delta z) - placeOrder w.val (D (localParameter w.val)) =
    if 1 < w.val t then 19 else 0 := by
  rw [order_div _ (Frobenius.derivative_ne m.properties.1 hD m.separating)
    (delta_ne_zero m.roots.inj)]
  split
  · rename_i hv
    have ht := (m.infinite hv).2.1
    have hn : (placeOrder w.val t : M) ≠ 0 := by rw [ht];simp
    have he := tame_order m.properties.1 w.property w.property.parameter hD hn
    rw [vandermonde_pole m hv]
    omega
  rename_i hv
  obtain ⟨a,ha⟩ := value_exists m.properties.1 (w:=w) (le_of_not_gt hv)
  obtain ⟨_,he,hv'⟩ := m.finite_index ha
  have hl := Polynomial.rootMultiplicity_le_one_of_separable (disc_separable k) a
  have hn : (placeOrder w.val (t-algebraMap k M a) : M) ≠ 0 := by
    rcases (show placeOrder w.val (t-algebraMap k M a) = 1 ∨
      placeOrder w.val (t-algebraMap k M a) = 2 by omega) with hh|hh
    · rw [hh,Int.cast_one];exact one_ne_zero
    rw [hh,Int.cast_ofNat];exact two_ne M
  have hr := tame_order m.properties.1 w.property w.property.parameter hD hn
  rw [map_sub,D.map_algebraMap,sub_zero] at hr
  omega

end Interpolation

end Septic.HasseWitt
