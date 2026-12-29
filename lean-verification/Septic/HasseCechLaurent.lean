import Septic.HasseSections
import Mathlib.Algebra.Polynomial.Laurent

/-! Записка 55. §4. Подстановка трансцендентного параметра в многочлены Лорана. -/
namespace Septic.HasseWitt
open Finset Polynomial Pic Ninety IntermediateField
open scoped Classical WithZero IntermediateField LaurentPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {w : Place k M} {d : ℕ} (ht : Transcendental k t)

namespace Cech

open LaurentPolynomial

include ht in
theorem parameter_ne : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

noncomputable def realize (ht : Transcendental k t) : k[T;T⁻¹] →+* M :=
  LaurentPolynomial.eval₂ (algebraMap k M) (Units.mk0 t (parameter_ne ht))

theorem realize_poly (P : k[X]) : realize ht (toLaurent P) = aeval t P := by
  rw [realize,eval₂_toLaurent]
  rfl

theorem realize_T (n : ℤ) : realize ht (T n) = t^n := by
  rw [realize,eval₂_T,Units.val_zpow_eq_zpow_val]
  rfl

theorem realize_C (a : k) : realize ht (LaurentPolynomial.C a) = algebraMap k M a :=
  eval₂_C _ _ _

theorem realize_single (n : ℤ) (a : k) :
    realize ht (Finsupp.single n a) = algebraMap k M a * t^n := by
  rw [single_eq_C_mul_T,map_mul,realize_C,realize_T]

theorem realize_injective : Function.Injective (realize ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨n,P,hp⟩ := exists_T_pow f
  have he : aeval t P = 0 := by rw [← realize_poly ht,hp,map_mul,hf,zero_mul]
  have hP : P = 0 := (transcendental_iff_injective.mp ht) (he.trans (map_zero _).symm)
  have hc := congrArg (fun y : k[T;T⁻¹] => y * T (-↑n)) hp
  simp only [hP,map_zero,zero_mul,mul_T_assoc,add_neg_cancel,T_zero,mul_one] at hc
  exact hc.symm

theorem realize_mem (f : k[T;T⁻¹]) : realize ht f ∈ k⟮t⟯ := by
  obtain ⟨n,P,hp⟩ := exists_T_pow f
  have he := realize_poly ht P
  rw [hp,map_mul,realize_T] at he
  rw [← mul_div_cancel_right₀ (realize ht f) (zpow_ne_zero (n:ℤ) (parameter_ne ht)),he]
  rw [zpow_natCast]
  exact (mem_adjoin_simple_iff k _).mpr ⟨P,X^n,by rw [map_pow,aeval_X]⟩


end Cech

end Septic.HasseWitt
