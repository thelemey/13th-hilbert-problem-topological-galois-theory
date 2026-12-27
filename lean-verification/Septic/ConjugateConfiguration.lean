import Septic.RadicalConjugate
import Septic.BranchClasses
import Septic.ProjectivePair

/-! Записка 44, §5. Смена независимых знаков переносит одновременно
семь корней и нормирующую матрицу. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F M : Type} [Field F] [Field M] {x y z : Label → M}

theorem Hamilton.map (h : Hamilton x) {N : Type} [Field N] (σ : M →+* N) :
    Hamilton (σ ∘ x) := by
  simp only [Hamilton,Function.comp_apply,← map_pow,← map_sum,h.1,h.2.1,h.2.2,map_zero,and_self]

theorem ProjectivePair.map (h : ProjectivePair x y) {N : Type} [Field N] (σ : M →+* N) :
    ProjectivePair (σ ∘ x) (σ ∘ y) := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  refine ⟨σ a,σ b,σ c,σ d,?_,fun i => ?_⟩
  · rw [← map_mul,← map_mul,← map_sub]
    exact (map_ne_zero_iff σ σ.injective).mpr hd
  · simpa only [map_add,map_mul] using congrArg σ (he i)

theorem conjugate_configuration [Algebra F M] [IsAlgClosed M] [CharZero M]
    {p q : M} {t : Label → F} (ht : Function.Injective t)
    (hp : Transcendental F p) (hq : Transcendental F⟮p⟯ q)
    (hy : ∀ i, y i^2 = moving p q (algebraMap F M (t i)))
    (hz : ∀ i, z i^2 = y i^2) (h : ProjectivePair x y) (hx : Hamilton x)
    (hn : ∃ i, x i ≠ 0) : ∃ r, ProjectivePair r z ∧ Hamilton r ∧ ∃ i, r i ≠ 0 := by
  obtain ⟨a,ha,he⟩ := branch_classes hp hq ht
  let T := F⟮p⟯⟮q⟯
  letI : CharZero F⟮p⟯ := RingHom.charZero F⟮p⟯.val.toRingHom
  letI : CharZero T := RingHom.charZero T.val.toRingHom
  obtain ⟨σ,hσ⟩ := radical_conjugate ha (fun i => (hy i).trans (he i).symm)
    (fun i => (hz i).trans ((hy i).trans (he i).symm))
  let j := σ.toAlgHom.toRingHom
  obtain ⟨i,hi⟩ := hn
  refine ⟨j ∘ x,?_,hx.map j,i,by simpa [j] using hi⟩
  rw [← show j ∘ y = z from funext hσ]
  exact h.map j

end Septic
