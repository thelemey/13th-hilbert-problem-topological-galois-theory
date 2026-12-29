import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Septic.FrobeniusBivectors

/-! Записка 55. §4. Подстановка s = z² в формальных степенных рядах. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch

noncomputable def ram (k : Type) [Field k] : k⟦X⟧ →ₐ[k] k⟦X⟧ :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (by decide : 2 ≠ 0))

theorem even_coeff (f : k⟦X⟧) (n : ℕ) :
    coeff (2*n) (ram k f) = coeff n f := by
  rw [ram,coe_substAlgHom,coeff_subst' (HasSubst.X_pow (by decide : 2 ≠ 0)),finsum_eq_single _ n]
  · rw [← pow_mul,coeff_X_pow_self,smul_eq_mul,mul_one]
  intro d hd
  rw [← pow_mul,coeff_X_pow,if_neg (by omega),smul_zero]

theorem odd_coeff (f : k⟦X⟧) (n : ℕ) :
    coeff (2*n+1) (ram k f) = 0 := by
  rw [ram,coe_substAlgHom,coeff_subst' (HasSubst.X_pow (by decide : 2 ≠ 0))]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [← pow_mul,coeff_X_pow,if_neg (by omega),smul_zero]

theorem injective (k : Type) [Field k] : Function.Injective (ram k) := by
  intro f g h
  ext n
  rw [← even_coeff f,← even_coeff g,h]

theorem ram_X : ram k X = X^2 := by
  rw [ram,coe_substAlgHom,subst_X (HasSubst.X_pow (by decide : 2 ≠ 0))]

theorem constant_ram (f : k⟦X⟧) : constantCoeff (ram k f) = constantCoeff f := by
  simpa only [Nat.mul_zero,coeff_zero_eq_constantCoeff_apply] using even_coeff f 0

theorem ram_fixed (f : k⟦X⟧) : rescale (-1:k) (ram k f) = ram k f := by
  ext n
  rw [coeff_rescale]
  rcases show ∃ d, n = 2*d ∨ n = 2*d+1 from ⟨n/2,by omega⟩ with ⟨d,rfl|rfl⟩
  · rw [pow_mul,neg_one_sq,one_pow,one_mul]
  rw [odd_coeff,mul_zero]


end Branch

end Septic.HasseWitt
