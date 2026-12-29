import Septic.HasseStarTests
import Septic.HasseSectionFrobenius

/-! Записка 55. §3. Отождествление Ходжа и все расширения скаляров, включая абсолютный Фробениус. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable {K : Type} [Field K]

theorem star_map (f : k →+* K) (p : Pair) (i j : Label) :
    f ((star k p).val i j) = (star K p).val i j := by
  simp [star,edge,apply_ite f]

variable [CharP k 17] [CharP K 17]

theorem detect_wedge (f : k →+* K) (p : Pair) (v : Positions four → Label → k) :
    f (detect k four p (wedge v)) = detect K four p (wedge (fun a => f ∘ v a)) := by
  rw [detect,detect,dualize_wedge,dualize_wedge,contraction_apply,contraction_apply]
  simp only [map_sum,map_mul,star_map,kernel_natural,Function.comp_def]

theorem extend_power (f : k →+* K) (I : Parts four) :
    extendScalars f four (powerWedge (labels k) I) = powerWedge (labels K) I := by
  rw [powerWedge,extend_wedge,powerWedge]
  congr 1
  funext a i
  simp [columns,labels]

theorem evaluation_sum (x : Exterior k four) (F : Dual k (Exterior k four)) :
    F x = ∑ I : Parts four, coefficient (labels k) I x * F (powerWedge (labels k) I) := by
  conv_lhs => rw [← expansion (labels_inj k) x]
  exact apply_combination (k:=k) (E:=Exterior k four) (ι:=Parts four) F (powerWedge (labels k))
    (fun I => coefficient (labels k) I x)

theorem detect_extension (f : k →+* K) (p : Pair) (x : Exterior k four) :
    f (detect k four p x) = detect K four p (extendScalars f four x) := by
  rw [evaluation_sum x,evaluation_sum (extendScalars f four x),map_sum]
  apply sum_congr rfl
  intro I _
  rw [standard_extension,map_mul,← extend_power f I,powerWedge,extend_wedge,detect_wedge]

theorem hodge_natural (f : k →+* K) (x : Exterior k true) :
    hodge K (extendScalars f true x) = extendScalars f false (hodge k x) := by
  apply detect_ext
  intro p
  rw [hodge_detect,← detect_extension,← detect_extension,hodge_detect]

theorem hodge_phi (x : Exterior k true) :
    hodge k (phi k true x) = phi k false (hodge k x) := hodge_natural _ x


end Wedges

end Septic.HasseWitt
