import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Записка 62. §6. Двойственное к фактору по константам в координатах. -/
namespace Septic.QuarticMotion
open Finset Equiv Module
open scoped Classical
variable {k I : Type} [Field k] [Fintype I]

def constantLine (k I : Type) [Field k] : Submodule k (I → k) :=
  Submodule.span k {fun _ => 1}

abbrev ModConstants (k I : Type) [Field k] := (I → k) ⧸ constantLine k I

def zeroTotal (k I : Type) [Field k] [Fintype I] : Submodule k (I → k) where
  carrier := {u | ∑ i, u i = 0}
  add_mem' := fun {u v} hu hv => by
    change ∑ i, (u i + v i) = 0
    rw [sum_add_distrib,show ∑ i, u i = 0 from hu,show ∑ i, v i = 0 from hv,add_zero]
  smul_mem' := fun c u hu => by
    change ∑ i, c * u i = 0
    rw [← mul_sum,show ∑ i, u i = 0 from hu,mul_zero]
  zero_mem' := by simp

noncomputable def axisClass (k : Type) [Field k] (i : I) : ModConstants k I :=
  (constantLine k I).mkQ (Pi.single i 1)

theorem class_expansion (x : I → k) :
    (constantLine k I).mkQ x = ∑ i, x i • axisClass k i := by
  have he : x = ∑ i, x i • (Pi.single i 1 : I → k) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [he]
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_smul _ _ _

noncomputable def dualCoordinates (k I : Type) [Field k] [Fintype I] :
    Dual k (ModConstants k I) →ₗ[k] zeroTotal k I where
  toFun f := ⟨fun i => f (axisClass k i),by
    change (∑ i, f (axisClass k i)) = 0
    have hz : (constantLine k I).mkQ (fun _ => 1) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span (Set.mem_singleton _))
    rw [class_expansion] at hz
    simp only [one_smul] at hz
    rw [← map_sum,hz,map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Septic.QuarticMotion
