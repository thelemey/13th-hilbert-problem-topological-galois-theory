import Septic.AmbientAutomorphism
import Septic.RadicalSubstitution

/-! Записка 44, §5. Любые два набора квадратных корней из независимых
классов сопряжены в произвольном алгебраически замкнутом надполе. -/
namespace Septic
open IntermediateField Module
variable {ι F M : Type} [Fintype ι] [Field F] [CharZero F] [Field M]
    [Algebra F M] [IsAlgClosed M] {a : ι → F} {x y : ι → M}

theorem radical_conjugate (h : IndependentSquares a)
    (hx : ∀ i, x i^2 = algebraMap F M (a i)) (hy : ∀ i, y i^2 = algebraMap F M (a i)) :
    ∃ σ : M ≃ₐ[F] M, ∀ i, σ (x i) = y i := by
  let L := adjoin F (Set.range x)
  letI : FiniteDimensional F L := (radical_bound hx).1
  let u (i : ι) : L := ⟨x i,subset_adjoin F _ (Set.mem_range_self i)⟩
  have hu (i) : u i^2 = algebraMap F L (a i) := Subtype.ext (hx i)
  have hm (i) : y i ∈ L := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((hy i).trans (hx i).symm) with he|he
    · rw [he]; exact (u i).property
    · rw [he]; exact L.neg_mem (u i).property
  let v (i : ι) : L := ⟨y i,hm i⟩
  have hv (i) : v i^2 = algebraMap F L (a i) := Subtype.ext (hy i)
  obtain ⟨f,hf⟩ := radical_substitution h hu (radical_degree h hx) hv
  let e := AlgEquiv.ofBijective f f.bijective
  obtain ⟨σ,hσ⟩ := extend_ambient (M := M) e.toRingEquiv
  have hk (z : F) : σ (algebraMap F M z) = algebraMap F M z :=
    (hσ (algebraMap F L z)).trans (congrArg L.val (e.commutes z))
  exact ⟨AlgEquiv.ofRingEquiv hk,fun i => (hσ (u i)).trans (congrArg L.val (hf i))⟩

end Septic
