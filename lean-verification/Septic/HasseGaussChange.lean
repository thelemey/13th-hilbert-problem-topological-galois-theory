import Septic.HasseGaussPlace
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Записка 55. §6. Две поперечные координаты, нормированные общим ненулевым скаляром. Обратная полиномиальная замена. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {a b c : M} {d : K}

theorem shifted_independent (hi : AlgebraicIndependent K ![a,b,c]) (hd : d ≠ 0) :
    AlgebraicIndependent K ![a,(b-a)/algebraMap K M d,(c-a^6)/algebraMap K M d] := by
  let R := MvPolynomial (Fin 3) K
  let p : Fin 3 → R := ![X 0,(X 1-X 0)*C (d⁻¹),(X 2-X 0^6)*C (d⁻¹)]
  let q : Fin 3 → R := ![X 0,X 0+X 1*C d,X 0^6+X 2*C d]
  let y := ![a,(b-a)/algebraMap K M d,(c-a^6)/algebraMap K M d]
  have hc : (C d : R) * C (d⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel₀ hd,map_one]
  have hc' : (C d : R) * (algebraMap K R) (d⁻¹) = 1 := hc
  have h1 : (aeval q).comp (aeval p) = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [p,q,mul_assoc,hc'] <;> rfl
  have h2 : (aeval ![a,b,c]).comp (aeval p) = (aeval y : R →ₐ[K] M) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [y,p,div_eq_mul_inv]
  rw [algebraicIndependent_iff_injective_aeval]
  change Function.Injective (aeval y : R →ₐ[K] M)
  rw [← h2]
  intro f g he
  have hh := congrArg (aeval q) (show aeval p f = aeval p g from hi he)
  change (aeval q).comp (aeval p) f = (aeval q).comp (aeval p) g at hh
  rwa [h1] at hh

end Septic.HasseWitt
