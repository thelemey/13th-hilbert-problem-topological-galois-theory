import Septic.HasseCofactors

/-! Записка 55. §4. Координаты вектора внешней степени как частные двух определителей. Базис клиньев степенных столбцов. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

noncomputable def cofactor (z : Label → k) (I : Parts four) : Dual k (Exterior k four) :=
  exteriorPower.alternatingMapLinearEquiv
    ((patched (rows z I) four).compLinearMap (augmentation k).subtype)

variable [CharP k 17] {z : Label → k}

theorem cofactor_wedge (z : Label → k) (I : Parts four) (v : Positions four → Label → k) :
    cofactor z I (wedge v) = patched (rows z I) four v := by
  rw [cofactor,wedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  have he (a : Positions four) : (augmentation k).subtype (center k (v a)) =
      fun i => -((∑ j, v a j) / 7) + v a i := by
    funext i
    change v a i - _ = _
    rw [sub_eq_add_neg,add_comm]
  simp only [he]
  exact patched_constants _ (rows_zero z I) four _ _

noncomputable def powerWedge (z : Label → k) (I : Parts four) := wedge (columns z I)

noncomputable def coefficient (z : Label → k) (I : Parts four) : Dual k (Exterior k four) :=
  (delta z)⁻¹ • cofactor z I

theorem on_section (hz : Function.Injective z) (I J : Parts four) :
    coefficient z I (powerWedge z J) = if I = J then 1 else 0 := by
  rw [coefficient,LinearMap.smul_apply,powerWedge,cofactor_wedge,smul_eq_mul]
  split
  · subst J;rw [rows_det,inv_mul_cancel₀ (delta_ne_zero hz)]
  rename_i h
  rw [rows_other z h,mul_zero]

theorem dual_expansion (hz : Function.Injective z) (F : Dual k (Exterior k four)) :
    F = ∑ I : Parts four, F (powerWedge z I) • coefficient z I := by
  apply eval_injective hz
  funext J
  change F (powerWedge z J) = (∑ I : Parts four, F (powerWedge z I) • coefficient z I) (powerWedge z J)
  simp [LinearMap.sum_apply,on_section hz]

omit [CharP k 17] in
theorem apply_combination {E ι : Type} [AddCommGroup E] [Module k E] [Fintype ι]
    (F : Dual k E) (x : ι → E) (c : ι → k) :
    F (∑ i, c i • x i) = ∑ i, c i * F (x i) := by
  simp only [map_sum,map_smul,smul_eq_mul]

omit [CharP k 17] in
theorem expansion_of_dual {E ι : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [Fintype ι] (u : ι → E) (d : ι → Dual k E)
    (h : ∀ F : Dual k E, F = ∑ i, F (u i) • d i) (x : E) :
    ∑ i, d i x • u i = x := by
  apply (Module.evalEquiv k E).injective
  apply LinearMap.ext
  intro F
  change F (∑ i, d i x • u i) = F x
  conv_rhs => rw [h F]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem expansion (hz : Function.Injective z) (x : Exterior k four) :
    ∑ I : Parts four, coefficient z I x • powerWedge z I = x := by
  letI := finite_exterior k four
  exact expansion_of_dual (powerWedge z) (coefficient z) (dual_expansion hz) x

noncomputable def powerCoordinates (hz : Function.Injective z) (four : Bool) :
    Exterior k four ≃ₗ[k] (Parts four → k) where
  toFun x I := coefficient z I x
  invFun c := ∑ I, c I • powerWedge z I
  left_inv := expansion hz
  right_inv c := by
    funext I
    dsimp only
    rw [apply_combination (E:=Exterior k four) (k:=k) (ι:=Parts four) (coefficient z I) (powerWedge z) c]
    simp [on_section hz]
  map_add' x y := by funext I;simp
  map_smul' a x := by funext I;simp


end Wedges

end Septic.HasseWitt
