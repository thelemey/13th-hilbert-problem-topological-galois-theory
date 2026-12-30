import Septic.CurveIndexHurwitzFixed
import Septic.ThresholdFano

/-! Записка 04. §5. Два трёхцикла с фиксированной буквой и выбор среднего блока. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano

def doubleThree : Perm Label := perm ![1,2,0,4,5,3,6] ![2,0,1,5,3,4,6] (by decide)
def middleBlock (i : Label) : Finset Label := {6,i,doubleThree i,doubleThree (doubleThree i)}
def cycleList (i l : Label) : Label → Label :=
  ![i,doubleThree i,doubleThree (doubleThree i),l,doubleThree l,doubleThree (doubleThree l),6]

theorem double_type : doubleThree.cycleType = {3,3} := by decide +kernel

theorem middle_closed : ∀ i r, r ∈ middleBlock i → doubleThree r ∈ middleBlock i := by
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem cycle_reorder (hi : i ≠ 6) (hj : j ∉ middleBlock i) :
    ∃ p : Perm Label, (∀ l, p l = cycleList i j l) ∧ Commute p doubleThree := by
  have he : ∀ i j, i ≠ 6 → j ∉ middleBlock i → ∀ u v, cycleList i j u = cycleList i j v → u = v :=
    by decide +kernel
  have hh : Function.Injective (cycleList i j) := fun u v => he i j hi hj u v
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hh)
  refine ⟨p,fun _ => rfl,Equiv.ext fun l => ?_⟩
  exact (by decide +kernel : ∀ i j l, cycleList i j (doubleThree l) = doubleThree (cycleList i j l)) i j l

theorem extra_edge (ha : TwoEdges a) (h : Crosses a doubleThree) :
    ∃ d : Label, (d = 1 ∨ d = 2) ∧
      ∃ l ∉ middleBlock (a 6), a (cycleList (a 6) l d) = l := by
  let i := a 6
  have hn : middleBlock i ≠ univ := (by decide +kernel : ∀ i, middleBlock i ≠ univ) i
  obtain ⟨r,hr,hx⟩ := h (middleBlock i) (insert_nonempty _ _) hn (middle_closed i)
  simp only [middleBlock,mem_insert,mem_singleton] at hr
  rcases hr with hr|hr|hr|hr <;> subst r
  · exact (hx (by simp [middleBlock,i])).elim
  · exact (hx (by simp [middleBlock,i,ha.flip])).elim
  · exact ⟨1,.inl rfl,_,hx,rfl⟩
  exact ⟨2,.inr rfl,_,hx,rfl⟩

end Septic.CurveIndex
