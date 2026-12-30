import Septic.QuarticMotionTripleTrace
import Septic.NinetyHodgeIntertwine

/-! Записка 62. §6. Двадцать чистых внешних произведений и матричные элементы перестановок. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

noncomputable def standardAxis (k : Type) [Field k] (i : Label) : standard k :=
  ⟨fun a => (axisDiff i a : k),by
    change (∑ a, (axisDiff i a : k)) = 0
    rw [← Int.cast_sum]
    simp [axisDiff,sum_sub_distrib]⟩

noncomputable def thirdAxis (k : Type) [Field k] (i : Fin 20) : Exterior k :=
  let v := basisTriples i
  exteriorPower.ιMulti k 3 ![standardAxis k v.1,standardAxis k v.2.1,standardAxis k v.2.2]

theorem third_components (i : Fin 20) (a b c : Label) :
    components k (thirdAxis k i) a b c = (thirdMinor i a b c : k) := by
  simp [thirdAxis,components_pure,Matrix.det_fin_three,thirdMinor,standardAxis]

variable [CharZero k]

noncomputable def readThird (k : Type) [Field k] [CharZero k] :
    Exterior k →ₗ[k] (Fin 20 → k) :=
  (Ninety.Hodge.restrict k).comp (exteriorEquiv k).toLinearMap

theorem read_entry (p : Perm Label) (i j : Fin 20) :
    readThird k (exteriorPower.map 3 (Ninety.Hodge.permute k p) (thirdAxis k i)) j =
      (thirdEntry p i j : k) := by
  change components k (exteriorPower.map 3 (Ninety.Hodge.permute k p) (thirdAxis k i))
    (basisTriples j).1 (basisTriples j).2.1 (basisTriples j).2.2 = _
  rw [← LinearMap.comp_apply,intertwines]
  exact third_components _ _ _ _

theorem read_axis (i : Fin 20) : readThird k (thirdAxis k i) = Pi.single i 1 := by
  have he : Ninety.Hodge.permute k 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  funext j
  have hh := read_entry (k:=k) 1 i j
  rw [he,exteriorPower.map_id,LinearMap.id_apply,third_identity] at hh
  simpa [Pi.single_apply,apply_ite Int.cast] using hh

end Septic.QuarticMotion
