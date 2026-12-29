import Septic.HasseFiberRadical

/-! Записка 55. §5. Единственное нильпотентное направление на двух особых слоях. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Polynomial
variable [CharP k 17] (t : Fin 18)

noncomputable def epsilon (k : Type) [Field k] (t : Fin 18) : AdjoinRoot (P k t) :=
  AdjoinRoot.mk (P k t) (reduced k t)

theorem epsilon_nil (k : Type) [Field k] [CharP k 17] :
    IsNilpotent (epsilon k t) := (nil_iff t _).mpr dvd_rfl

theorem epsilon_ne (k : Type) [Field k] [CharP k 17] (ht : t.val = 11 ∨ t.val = 12) :
    epsilon k t ≠ 0 := by
  obtain ⟨a,ha⟩ := L_branch t k ht
  intro h
  rw [epsilon,AdjoinRoot.mk_eq_zero,fiber_factor,ha] at h
  have he : X - C a ∣ (1:k[X]) :=
    (mul_dvd_mul_iff_left (reduced_sep t k).ne_zero).mp (by rwa [mul_one])
  exact not_isUnit_X_sub_C a (isUnit_of_dvd_one he)

theorem scalar_multiple {a : k} (ha : L k t = X - C a) (q : k[X]) :
    AdjoinRoot.mk (P k t) (reduced k t * q) = q.eval a • epsilon k t := by
  rw [epsilon,AdjoinRoot.smul_mk,smul_eq_C_mul,AdjoinRoot.mk_eq_mk,fiber_factor,ha,
    mul_comm (C _),← mul_sub]
  exact mul_dvd_mul_left _ X_sub_C_dvd_sub_C_eval

theorem kernel_line (k : Type) [Field k] [CharP k 17] (ht : t.val = 11 ∨ t.val = 12) :
    LinearMap.ker (fiberFrob k t).toLinearMap = k ∙ epsilon k t := by
  obtain ⟨a,ha⟩ := L_branch t k ht
  ext x
  rw [LinearMap.mem_ker,AlgHom.toLinearMap_apply,Submodule.mem_span_singleton]
  constructor
  · rw [(fiber_kernel t x).1]
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [nil_iff]
      rintro ⟨q,rfl⟩
      exact ⟨q.eval a,(scalar_multiple t ha q).symm⟩
  rintro ⟨c,rfl⟩
  rw [map_smul,((fiber_kernel t _).1.mpr (epsilon_nil t k)),smul_zero]

theorem kernel_dimension (k : Type) [Field k] [CharP k 17] :
    finrank k (LinearMap.ker (fiberFrob k t).toLinearMap) =
      if t.val = 11 ∨ t.val = 12 then 1 else 0 := by
  split
  · rename_i ht
    rw [kernel_line t k ht,finrank_span_singleton (epsilon_ne t k ht)]
  rename_i ht
  have he : LinearMap.ker (fiberFrob k t).toLinearMap = ⊥ := by
    ext x
    rw [LinearMap.mem_ker,AlgHom.toLinearMap_apply,(fiber_kernel t x).1,Submodule.mem_bot]
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [nil_iff,AdjoinRoot.mk_eq_zero,fiber_factor,L_simple t k ht,mul_one]
  rw [he,finrank_bot]


end Wedges

end Septic.HasseWitt
