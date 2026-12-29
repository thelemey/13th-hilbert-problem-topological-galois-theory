import Septic.HasseSorted
import Septic.HasseRemainder
import Septic.VandermondeSign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Записка 55. §3. Столбцы степеней корней порождают пространство по модулю постоянных. Вычислено действие Фробениуса. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {four : Bool} {M : Type} [Field M]

def successor : Fin 6 ≃ PowerIndex where
  toFun i := ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  invFun i := ⟨i.val-1,by have := mem_Icc.mp i.property;omega⟩
  left_inv _ := by ext;simp
  right_inv i := by
    apply Subtype.ext
    have := mem_Icc.mp i.property
    exact Nat.sub_add_cancel this.1

def mix (z : Label → M) : (PowerIndex → M) →ₗ[M] (Label → M) where
  toFun c i := ∑ j : PowerIndex, c j * z i ^ j.val
  map_add' c u := by ext;simp [add_mul,sum_add_distrib]
  map_smul' a c := by ext;simp [mul_sum,mul_assoc]

theorem mix_apply (z : Label → M) (c : PowerIndex → M) (i : Label) :
    mix z c i = ∑ j : Fin 6, c (successor j) * z i ^ (j.val+1) :=
  (Equiv.sum_comp successor (fun j => c j * z i ^ j.val)).symm

theorem mix_spans {z : Label → M} (h : Function.Injective z) (v : Label → M) :
    ∃ (a : M) (c : PowerIndex → M), ∀ i, v i = a + mix z c i := by
  have hu : IsUnit (Matrix.vandermonde z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h))
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  refine ⟨x 0,fun j => x (successor.symm j).succ,fun i => ?_⟩
  rw [← hx,mix_apply,Matrix.mulVec,dotProduct]
  simp only [Matrix.vandermonde_apply,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,Equiv.symm_apply_apply,mul_comm]

def columns (z : Label → M) (I : Parts four) (a : Positions four) (i : Label) :=
  z i ^ part I a

theorem mix_standard (z : Label → M) (I : Parts four) :
    (fun a => mix z (standard M I a)) = columns z I := by
  funext a i
  change (∑ j : PowerIndex, standard M I a j * z i ^ j.val) = z i ^ part I a
  simp [standard,Pi.basisFun_apply,Pi.single_apply,ite_mul,pick]

def powerColumn (t : M) (I : Parts four) (a : Positions four) (j : PowerIndex) :=
  entry t j.val (part I a)

theorem power_mix [CharP M 17] {t : M} {z : Label → M}
    (h : ∀ i, f t t (t^6) (z i) = 0) (I : Parts four) (a : Positions four) (i : Label) :
    columns z I a i ^ 17 = entry t 0 (part I a) + mix z (powerColumn t I a) i := by
  rw [columns,← pow_mul,mul_comm (part I a),power_expansion (h i),mix_apply]
  rfl

end Septic.HasseWitt
