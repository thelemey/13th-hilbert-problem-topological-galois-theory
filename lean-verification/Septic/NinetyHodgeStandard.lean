import Septic.NinetyHodgeDimension
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Записка 52. §4. Стандартное представление как прямое слагаемое пространства на семи буквах. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

abbrev Ambient (k : Type) := Label → k

def total (k : Type) [Field k] : Ambient k →ₗ[k] k where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

abbrev standard (k : Type) [Field k] := LinearMap.ker (total k)

def project (k : Type) [Field k] : Ambient k →ₗ[k] standard k where
  toFun x := ⟨x - Pi.single (6 : Label) (total k x),by
    rw [LinearMap.mem_ker,map_sub]
    have hh (t : k) : total k (Pi.single (6 : Label) t) = t := by
      change ∑ i, Pi.single (6 : Label) t i = t
      simp [Pi.single_apply]
    rw [hh,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change x+y - Pi.single (6 : Label) (total k (x+y)) = (x - _) + (y - _)
    rw [map_add,Pi.single_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change c • x - Pi.single (6 : Label) (total k (c • x)) = c • (x - _)
    rw [map_smul,smul_sub,Pi.single_smul']

theorem project_subtype (x : standard k) :
    project k x.val = x := by
  apply Subtype.ext
  change x.val - Pi.single (6 : Label) (total k x.val) = x.val
  rw [LinearMap.mem_ker.mp x.property,Pi.single_zero,sub_zero]

theorem project_small (x : Ambient k) {i : Label} (hi : i < 6) :
    (project k x).val i = x i := by
  change x i - (Pi.single (6 : Label) (total k x) : Ambient k) i = x i
  rw [Pi.single_eq_of_ne hi.ne,sub_zero]

theorem standard_rank : finrank k (standard k) = 6 := by
  have ht : Function.Surjective (total k) := by
    intro t
    refine ⟨Pi.single (6 : Label) t,?_⟩
    change ∑ i, Pi.single (6 : Label) t i = t
    simp [Pi.single_apply]
  have h := (total k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top,finrank_self] at h
  have hr : finrank k (Ambient k) = 7 := by simp [Ambient,Label]
  rw [hr] at h
  exact Nat.add_left_cancel (show 1 + finrank k (standard k) = 1+6 from h)

end Hodge

end Septic.Ninety
