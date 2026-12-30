import Septic.CurveIndexTripleModel
import Septic.ThresholdFanoMarks

/-! Записка 04. §6. Два квадратичных выражения в массиве троек и их эквивариантность. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm Threshold.Fano
open scoped Classical
variable {K L : Type} [Field K] [Field L] {c : Array3 K}

def starSum (c : Array3 K) (i : Label) := ∑ j, ∑ l, (c i j l)^2

def planeSum (c : Array3 K) (x : Planes) :=
  ∑ i, ∑ j, (c i j (x.val.val i j))^2

def relabel (c : Array3 K) (g : Perm Label) : Array3 K :=
  fun i j l => c (g i) (g j) (g l)

theorem star_move (c : Array3 K) (g : Perm Label) (i : Label) :
    starSum (relabel c g) i = starSum c (g i) := by
  unfold starSum relabel
  rw [← Equiv.sum_comp g (fun j => ∑ l, c (g i) j l ^ 2)]
  exact sum_congr rfl fun j _ => Equiv.sum_comp g (fun l => c (g i) (g j) l ^ 2)

theorem plane_move (c : Array3 K) (g : Perm Label) (x : Planes) :
    planeSum (relabel c g) x = planeSum c (g • x) := by
  have he (i j : Label) : (g • x).val.val (g i) (g j) = g (x.val.val i j) := by
    change g (x.val.val (g.symm (g i)) (g.symm (g j))) = _
    rw [g.symm_apply_apply,g.symm_apply_apply]
  unfold planeSum relabel
  rw [← Equiv.sum_comp g (fun i => ∑ j, c i j ((g • x).val.val i j) ^ 2)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp g (fun j => c (g i) j ((g • x).val.val (g i) j) ^ 2)]
  simp only [he]

theorem star_map (φ : K →+* L) (c : Array3 K) (i : Label) :
    φ (starSum c i) = starSum (fun x y z => φ (c x y z)) i := by
  simp only [starSum,map_sum,map_pow]

theorem plane_map (φ : K →+* L) (c : Array3 K) (x : Planes) :
    φ (planeSum c x) = planeSum (fun i j l => φ (c i j l)) x := by
  simp only [planeSum,map_sum,map_pow]

end Septic.CurveIndex
