import Septic.CubicObstruction
import Septic.PolynomialParameter
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Derivation.Basic

/-! Записка 49, §7. Переход от элемента поля F(x)
к взаимно простым числителю и знаменателю. -/
namespace Septic.Deformation
open Polynomial IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x v : M} {u l b : F}

theorem reduced (hx : Transcendental F x) (hv : v ∈ F⟮x⟯) :
    ∃ P Q : F[X], Q ≠ 0 ∧ IsCoprime P Q ∧ aeval x P / aeval x Q = v := by
  obtain ⟨_,_,_,_,he⟩ := parameter_fraction hx
  let z : F⟮x⟯ := ⟨v,hv⟩
  let P := IsFractionRing.num F[X] z
  let Q := IsFractionRing.den F[X] z
  refine ⟨P,Q,mem_nonZeroDivisors_iff_ne_zero.mp Q.property,
    (IsFractionRing.num_den_reduced F[X] z).isCoprime,?_⟩
  rw [← he,← he,IsScalarTower.algebraMap_apply F[X] F⟮x⟯ M,
    IsScalarTower.algebraMap_apply F[X] F⟮x⟯ M,← map_div₀,IsFractionRing.mk'_num_den']
  rfl

theorem parameter_obstruction [CharZero F] [IsAlgClosed F]
    (hx : Transcendental F x) (hv : v ∈ F⟮x⟯)
    (d : Derivation F M M) (hd : d x = 1) (h₀ : u ≠ 0) (h₁ : u+1 ≠ 0)
    (he : 2*aeval x (cubic u)*d v - aeval x (derivative (cubic u))*v =
      aeval x (variation u l b)) : b = 0 := by
  obtain ⟨P,Q,hq,hc,rfl⟩ := reduced hx hv
  apply rational_obstruction (l := l) h₀ h₁ hq hc
  apply (transcendental_iff_injective.mp hx)
  have hn : aeval x Q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hq
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  rw [d.leibniz_div,Derivation.map_aeval,Derivation.map_aeval,hd] at he
  simp only [smul_eq_mul,mul_one] at he
  field_simp at he
  linear_combination he

end Septic.Deformation
