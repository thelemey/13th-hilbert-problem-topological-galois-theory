import Septic.ThresholdFano

/-! Записка 53. Для каждого из двух типов циклов шесть разных неподвижных разметок получаются из централизатора. -/
namespace Septic.Threshold
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
namespace Fano

def g2 : Perm Label := perm ![0,1,2,4,3,6,5] ![0,1,2,4,3,6,5] (by decide)

def g3 : Perm Label := perm ![0,3,4,5,6,1,2] ![0,5,6,1,2,3,4] (by decide)

def r2 : Fin 6 → Perm Label :=
  ![perm ![0,2,1,6,5,3,4] ![0,2,1,5,6,4,3] (by decide),
    perm ![0,2,1,6,5,4,3] ![0,2,1,6,5,4,3] (by decide),
    perm ![1,2,0,6,5,3,4] ![2,0,1,5,6,4,3] (by decide),
    perm ![1,2,0,6,5,4,3] ![2,0,1,6,5,4,3] (by decide),
    perm ![2,1,0,6,5,3,4] ![2,1,0,5,6,4,3] (by decide),
    perm ![2,1,0,6,5,4,3] ![2,1,0,6,5,4,3] (by decide)]

def r3 : Fin 6 → Perm Label :=
  ![perm ![0,5,6,1,2,3,4] ![0,3,4,5,6,1,2] (by decide),
    perm ![0,5,2,1,4,3,6] ![0,3,2,5,4,1,6] (by decide),
    perm ![0,5,4,1,6,3,2] ![0,3,6,5,2,1,4] (by decide),
    perm ![0,6,5,2,1,4,3] ![0,4,3,6,5,2,1] (by decide),
    perm ![0,6,1,2,3,4,5] ![0,2,3,4,5,6,1] (by decide),
    perm ![0,6,3,2,5,4,1] ![0,6,3,2,5,4,1] (by decide)]

theorem fixed_six {g : Perm Label} (r : Fin 6 → Perm Label)
    (hg : g ∈ H) (hc : ∀ i j, g (r i j) = r i (g j))
    (hi : Function.Injective fun i => plane (r i)) :
    ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, g • f i = f i := by
  refine ⟨_,hi,fun i => ?_⟩
  have he : g * r i = r i * g := Equiv.ext (hc i)
  apply Subtype.ext
  change g • (r i • base) = r i • base
  rw [← mul_smul,he,mul_smul,mem_stabilizer_iff.mp hg]

set_option maxHeartbeats 850000

theorem fixed_two :
    ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, g2 • f i = f i := by
  refine fixed_six r2 (mem_H (by decide)) (by decide) ?_
  let t (x : Planes) := (x.val.val 0 3,x.val.val 1 3)
  have he : ∀ i j, t (plane (r2 i)) = t (plane (r2 j)) → i = j := by unfold t; decide
  exact fun i j h => he i j (congrArg t h)

theorem fixed_three :
    ∃ f : Fin 6 → Planes, Function.Injective f ∧ ∀ i, g3 • f i = f i := by
  refine fixed_six r3 (mem_H (by decide)) (by decide) ?_
  let t (x : Planes) := (x.val.val 0 1,x.val.val 1 3)
  have he : ∀ i j, t (plane (r3 i)) = t (plane (r3 j)) → i = j := by unfold t; decide
  exact fun i j h => he i j (congrArg t h)

end Fano

end Septic.Threshold
