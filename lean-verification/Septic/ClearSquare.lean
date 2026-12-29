import Septic.ParameterObstruction

/-! Записка 49, §7. Если f без кратных корней и f r²
является многочленом, то r уже многочлен. -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    [CharZero F] [IsAlgClosed F] {u : F} {x r : M} {B : F[X]}

theorem clear_square (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0)
    (hx : Transcendental F x) (hr : r ∈ F⟮x⟯)
    (he : aeval x (cubic u)*r^2 = aeval x B) :
    ∃ R : F[X], aeval x R = r ∧ cubic u*R^2 = B := by
  obtain ⟨P,Q,hq,hc,h⟩ := reduced hx hr
  have hn := (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hq
  have hh : cubic u * P^2 = B * Q^2 := by
    apply transcendental_iff_injective.mp hx
    rw [map_mul,map_mul,map_pow,map_pow,← he,← h,div_pow]
    field_simp
  have hd : Q^2 ∣ cubic u := (hc.symm.pow_left.pow_right).dvd_of_dvd_mul_right
    (by rw [hh]; exact dvd_mul_left _ _)
  have ht : Q.natDegree = 0 := by
    by_contra ht
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q (by rw [degree_eq_natDegree hq]; simpa using ht)
    have hw := (le_rootMultiplicity_iff (cubic_ne u) (a := a) (n := 2)).mpr
      ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ha) 2).trans hd)
    exact (by decide : ¬ (2:ℕ) ≤ 1) (hw.trans (cubic_simple h₀ h₁ a))
  let R := P*C (Q.coeff 0)⁻¹
  have hv : aeval x R = r := by
    rw [← h,div_eq_mul_inv]
    unfold R
    rw [map_mul,aeval_C,map_inv₀,← aeval_C (x := x),← eq_C_of_natDegree_eq_zero ht]
  refine ⟨R,hv,transcendental_iff_injective.mp hx ?_⟩
  rw [map_mul,map_pow,hv,he]

end Septic.Deformation
