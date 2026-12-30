import Septic.CostSectionDet
import Septic.CostSupport

/-! Записка 60. §4. Ядро одновременного вычисления в точках совпадает с исходным идеалом сечения. -/
namespace Septic.Cost
open Finset MvPolynomial
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ}
    {A : Fin (m+r) × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable [CharZero M]

noncomputable def sectionEval (A : Fin n × Fin (m+1) → M) :
    RootRing M (m+1) →ₐ[M] (PlanePoints A → M) where
  toFun p t := aeval t.val p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_mul' p q := funext fun _ => map_mul _ p q
  map_add' p q := funext fun _ => map_add _ p q
  commutes' c := funext fun _ => AlgHom.commutes _ c

theorem section_kernel [IsAlgClosed M]
    (hd : ∀ t, PlaneSol A t → aeval t (secantMatrix A t).det ≠ 0) :
    sectionIdeal A = RingHom.ker (sectionEval A) := by
  apply le_antisymm
  · intro p hp
    apply RingHom.mem_ker.mpr
    exact funext fun t => (section_point.mpr t.property) hp
  intro p hp
  refine supported_mem (fun t ht => ⟨_,hd t (section_point.mp ht),
    section_annihilate (section_point.mp ht)⟩) ?_
  intro t ht
  exact congrFun (RingHom.mem_ker.mp hp) ⟨t,section_point.mp ht⟩

theorem section_separate (hs : PlaneSol A s) (ht : PlaneSol A t) (hne : s ≠ t) :
    aeval s (secantMatrix A t).det = 0 := by
  by_contra hn
  apply hne
  funext i
  have he := RingHom.mem_ker.mp ((section_point.mpr hs) (section_annihilate ht i))
  rw [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

end Septic.Cost
