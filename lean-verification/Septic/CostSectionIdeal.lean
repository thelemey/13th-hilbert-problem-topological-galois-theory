import Septic.CostPlaneCount
import Septic.CostConeMoments
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! Записка 60. §4. Идеал аффинного сечения задан исходными элементарными симметрическими многочленами. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

noncomputable def linearRow (A : Fin n × Fin (m+1) → M) (i : Fin n) : RootRing M (m+1) :=
  ∑ l, C (A (i,l)) * X l

noncomputable def sectionIdeal (A : Fin n × Fin (m+1) → M) : Ideal (RootRing M (m+1)) :=
  Ideal.span (insert (X 0 - 1) (Set.range fun j : Fin m =>
    aeval (linearRow A) (esymm (Fin n) M (j.val+1))))

theorem eval_row (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (i) :
    aeval t (linearRow A i) = plane A t i := by
  simp [linearRow,plane]

theorem eval_rows (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (p : RootRing M n) :
    aeval t (aeval (linearRow A) p) = aeval (plane A t) p := by
  have he : (aeval t).comp (aeval (linearRow A)) = aeval (plane A t) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,eval_row]
  exact DFunLike.congr_fun he p

theorem section_point [CharZero M] {A : Fin (m+r) × Fin (m+1) → M} :
    sectionIdeal A ≤ RingHom.ker (aeval t) ↔ PlaneSol A t := by
  rw [PlaneSol,← cone_moments (k:=M) (r:=r),sectionIdeal,Ideal.span_le,
    Set.insert_subset_iff,coneIdeal,Ideal.span_le]
  simp only [Set.range_subset_iff,SetLike.mem_coe,RingHom.mem_ker,eval_rows,map_sub,aeval_X,map_one,sub_eq_zero]

theorem section_moments (A : Fin n × Fin (m+1) → M) (j : Fin m) :
    ∑ i, (linearRow A i) ^ (j.val+1) ∈ sectionIdeal A := by
  have he (d : ℕ) (hd : 0 < d) (hm : d ≤ m) :
      aeval (linearRow A) (esymm (Fin n) M d) ∈ sectionIdeal A := by
    apply Ideal.subset_span
    exact .inr ⟨⟨d-1,by omega⟩,by simp [Nat.sub_add_cancel hd]⟩
  have hh : aeval (linearRow A) (psum (Fin n) M (j.val+1)) =
      ∑ i, (linearRow A i) ^ (j.val+1) := by simp only [psum,map_sum,map_pow,aeval_X]
  rw [← hh,psum_eq_mul_esymm_sub_sum _ _ _ (by omega),map_sub,map_mul,map_sum]
  apply (sectionIdeal A).sub_mem ((sectionIdeal A).mul_mem_left _ (he _ (by omega) (by omega)))
  apply Ideal.sum_mem
  intro u hu
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
  rw [map_mul,map_mul]
  exact Ideal.mul_mem_right _ _ ((sectionIdeal A).mul_mem_left _ (he _ h₁ (by omega)))

end Septic.Cost
