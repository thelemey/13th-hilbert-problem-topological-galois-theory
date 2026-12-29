import Septic.HasseValuationQuotient
import Septic.HasseQuadraticSpecialization
import Septic.FrobeniusValues

/-! Записка 55. §6. Выбор места над 17 с заданным знаком корня и вычисление вычета λ. -/
namespace Septic.HasseWitt
open Polynomial
variable {K : Type} [Field K] [CharZero K] {r : K} (hr : r^2 = 21)

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

include hr in
theorem quadratic_place :
    ∃ W : ValuationSubring K, CharP (Resid W) 17 ∧ Reduces W r 2 ∧
      Reduces W ((3 + 2*r)/9) 14 ∧ Reduces W 17 0 := by
  let g := (aeval r : ℤ[X] →ₐ[ℤ] K).toRingHom
  let e := (aeval (2:ZMod 17) : ℤ[X] →ₐ[ℤ] ZMod 17).toRingHom
  have he : Function.Surjective e := by
    intro a
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective a
    exact ⟨m,map_intCast e m⟩
  obtain ⟨W,j,hj,hv⟩ := quotient_place g e he (specialize_relation hr Frobenius.reduction.1)
  letI := j.toAlgebra
  letI := charP_of_injective_algebraMap' (ZMod 17) (Resid W) 17
  have hh := hv X
  change Reduces W (aeval r (X:ℤ[X])) (j (aeval (2:ZMod 17) (X:ℤ[X]))) at hh
  rw [aeval_X,aeval_X,map_ofNat] at hh
  have hz := Reduces.ofNat W 17
  have hzero : (17:Resid W) = 0 := by
    exact_mod_cast (show (↑(17:ℕ) : Resid W) = 0 by rw [CharP.cast_eq_zero_iff _ 17])
  rw [hzero] at hz
  have hn : (9:Resid W) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using (hj.ne Frobenius.reduction.2.2.1)
  have heq : (3+2*(2:Resid W))/9 = 14 := by
    apply (div_eq_iff hn).mpr
    rw [mul_comm (14:Resid W)]
    simpa only [map_ofNat,map_add,map_mul] using congrArg j Frobenius.reduction.2.1.symm
  refine ⟨W,inferInstance,hh,?_,hz⟩
  rw [← heq]
  exact ((Reduces.ofNat W 3).add ((Reduces.ofNat W 2).mul hh)).div (Reduces.ofNat W 9) hn

end Septic.HasseWitt
