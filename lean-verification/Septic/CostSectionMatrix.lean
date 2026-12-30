import Septic.CostSectionIdeal
import Septic.CostDivided

/-! Записка 60. §4. Определитель матрицы разделённых разностей аннулирует каждый сдвиг координаты по модулю идеала сечения. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

noncomputable def secantMatrix (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) :
    Matrix (Fin (m+1)) (Fin (m+1)) (RootRing M (m+1)) :=
  Matrix.of (Fin.cases (fun l => if l = 0 then 1 else 0)
    (fun j l => ∑ i, divided (linearRow A i) (C (plane A t i)) j.val * C (A (i,l))))

noncomputable def displacement (t : Fin (m+1) → M) (l : Fin (m+1)) : RootRing M (m+1) :=
  X l - C (t l)

theorem row_difference (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (i) :
    ∑ l, C (A (i,l)) * displacement t l = linearRow A i - C (plane A t i) := by
  simp only [displacement,mul_sub,sum_sub_distrib,linearRow,plane,map_sum,map_mul]

theorem secant_succ (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (j : Fin m) :
    (secantMatrix A t).mulVec (displacement t) j.succ =
      (∑ i, linearRow A i ^ (j.val+1)) - C (∑ i, plane A t i ^ (j.val+1)) := by
  simp only [Matrix.mulVec,dotProduct,secantMatrix,Matrix.of_apply,Fin.cases_succ,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,row_difference,divided_mul,sum_sub_distrib,map_sum,map_pow]

theorem section_annihilate (ht : PlaneSol A t) (l) :
    (secantMatrix A t).det * (X l - C (t l)) ∈ sectionIdeal A := by
  apply adjugate_mem (u:=displacement t)
  intro j
  cases j using Fin.cases with
  | zero =>
    simp [Matrix.mulVec,dotProduct,secantMatrix,ite_mul,displacement,ht.1]
    exact Ideal.subset_span (Set.mem_insert _ _)
  | succ j =>
    rw [secant_succ,ht.2 j,map_zero,sub_zero]
    exact section_moments _ j

end Septic.Cost
