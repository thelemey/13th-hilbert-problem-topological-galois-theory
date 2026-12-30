import Septic.CostSectionKernel

/-! Записка 60. §4. Интерполяция определителями и разложение координатной алгебры в произведение полей. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin (m+r) × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable [CharZero M]

theorem section_surjective [Finite (PlanePoints A)]
    (hd : ∀ t, PlaneSol A t → aeval t (secantMatrix A t).det ≠ 0) :
    Function.Surjective (sectionEval A) := by
  letI := Fintype.ofFinite (PlanePoints A)
  let d (t : PlanePoints A) := (secantMatrix A t.val).det
  intro f
  let p (t : PlanePoints A) := C (f t / aeval t.val (d t)) * d t
  refine ⟨∑ t, p t,funext fun s => ?_⟩
  change aeval s.val (∑ t, p t) = f s
  rw [map_sum,sum_eq_single_of_mem s (mem_univ _)]
  · unfold p
    rw [map_mul,aeval_C,Algebra.algebraMap_self,RingHom.id_apply]
    exact div_mul_cancel₀ _ (hd _ s.property)
  intro t _ ht
  have hn : s.val ≠ t.val := fun h => ht (Subtype.ext h.symm)
  simp [p,d,section_separate s.property t.property hn]

open scoped QuotientGroup in
noncomputable def section_product [IsAlgClosed M] [Finite (PlanePoints A)]
    (hd : ∀ t, PlaneSol A t → aeval t (secantMatrix A t).det ≠ 0) :
    (RootRing M (m+1) ⧸ sectionIdeal A) ≃ₐ[M] (PlanePoints A → M) :=
  (Ideal.quotientEquivAlgOfEq M (section_kernel hd)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (section_surjective hd))

end Septic.Cost
