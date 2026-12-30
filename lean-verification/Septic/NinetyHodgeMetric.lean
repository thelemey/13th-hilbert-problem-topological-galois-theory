import Septic.NinetyHodgeMinors
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! Записка 52. §4. Скалярное произведение на внешней степени как определитель попарных произведений. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

def metric (k : Type) [Field k] : standard k →ₗ[k] Module.Dual k (standard k) where
  toFun x := {
    toFun y := ∑ i, x.val i * y.val i
    map_add' _ _ := by simp [mul_add,sum_add_distrib]
    map_smul' c y := by
      change ∑ i, x.val i * (c*y.val i) = c * ∑ i, x.val i * y.val i
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [add_mul,sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    simp [mul_sum,mul_assoc]

noncomputable def inner3 (k : Type) [Field k] :
    Exterior k →ₗ[k] Module.Dual k (Exterior k) :=
  (pairingDual k (standard k) 3).comp (exteriorPower.map 3 (metric k))

theorem gram (x y : Fin 3 → standard k) :
    inner3 k (ιMulti k 3 x) (ιMulti k 3 y) =
      (Matrix.of fun i j => metric k (x j) (y i)).det := by
  rw [inner3,LinearMap.comp_apply,map_apply_ιMulti,pairingDual_ιMulti_ιMulti]
  rfl

def delta (k : Type) [Field k] (a : Label) : standard k :=
  project k (Pi.single a 1)

theorem metric_delta (a : Label) (v : standard k) :
    metric k (delta k a) v = v.val a - v.val 6 := by
  have ht : total k (Pi.single a 1) = 1 := by
    change ∑ i, (Pi.single a 1 : Ambient k) i = 1
    simp [Pi.single_apply]
  change ∑ i, ((Pi.single a 1 : Ambient k) i -
    (Pi.single (6 : Label) (total k (Pi.single a 1)) : Ambient k) i) * v.val i = _
  rw [ht]
  simp [sub_mul,sum_sub_distrib,Pi.single_apply]

noncomputable def basicWedge (k : Type) [Field k] (a b c : Label) : Exterior k :=
  ιMulti k 3 (delta k ∘ ![a,b,c])

set_option maxHeartbeats 650000 in
theorem inner_basic (a b c : Label) (v : Fin 3 → standard k) :
    inner3 k (basicWedge k a b c) (ιMulti k 3 v) =
      components k (ιMulti k 3 v) a b c - components k (ιMulti k 3 v) a b 6 +
      components k (ιMulti k 3 v) a c 6 - components k (ιMulti k 3 v) b c 6 := by
  rw [basicWedge,gram]
  simp [components_pure,Matrix.det_fin_three,metric_delta]
  ring

end Hodge

end Septic.Ninety
