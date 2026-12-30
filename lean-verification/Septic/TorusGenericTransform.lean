import Septic.TorusRootAction
import Septic.HasseChangeBasis
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 57. §5. Общая подстановка Чирнгаузена даёт алгебраически независимые корни. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

noncomputable def transform (x t : Fin n → Ω) (i : Fin n) : Ω := ∑ j, x i ^ j.val * t j

theorem transform_map {M : Type} [Field M] (f : Ω →+* M) (x t : Fin n → Ω) :
    f ∘ transform x t = transform (f ∘ x) (f ∘ t) := by
  funext i
  simp only [Function.comp_apply,transform,map_sum,map_pow,map_mul]

theorem transform_independent {z : Fin n → k} (hz : Function.Injective z)
    (ht : AlgebraicIndependent k y) :
    AlgebraicIndependent k (transform (algebraMap k Ω ∘ z) y) := by
  let V := Matrix.vandermonde z
  have hv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz))
  let w := transform (algebraMap k Ω ∘ z) y
  let B := generated k w
  apply HasseWitt.independent_generators ht
  intro i
  have he : (∑ j, algebraMap k Ω (V⁻¹ i j) * w j) = y i := by
    have hh (j) : w j = ∑ l, algebraMap k Ω (V j l) * y l := by
      simp only [V,w,transform,Matrix.vandermonde_apply,Function.comp_apply,map_pow]
    simp only [hh,mul_sum,← mul_assoc,← map_mul]
    rw [sum_comm]
    simp only [← sum_mul,← map_sum,← Matrix.mul_apply,hv,Matrix.one_apply]
    simp [ite_mul]
  rw [← he]
  exact B.sum_mem fun j _ => B.mul_mem (B.algebraMap_mem _) (inside k w j).property

end Septic.Torus
