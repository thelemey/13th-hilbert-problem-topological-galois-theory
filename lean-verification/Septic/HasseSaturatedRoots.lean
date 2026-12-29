import Septic.HasseGenericPermutations
import Septic.HasseResidueLifts
import Septic.HasseResidueDegree
import Septic.HasseGaussField

/-! Записка 55. §7. Равенство степеней и совместимость автоморфизмов из степени поля семи вычетов. -/
namespace Septic.HasseWitt
open IntermediateField Polynomial Module Equiv
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {a b c : K} {x : Label → M}
    (hx : RootLabels (algebraMap K M a) (algebraMap K M b) (algebraMap K M c) x)
    (hg : adjoin K (Set.range x) = ⊤)
variable {V : ValuationSubring M} {k : Type} [Field k] [Algebra k (Resid V)]
    (hb : BaseResidue K k V) (hl : BaseLifts K k V)
    {z : Label → Resid V} (hz : ∀ i, Reduces V (x i) (z i))
    (hd : finrank k (labelField k z) = 5040)

variable [CharZero K]
include hx hg hb hd

theorem saturated_roots :
    finrank K M = 5040 ∧ adjoin k (Set.range z) = ⊤ ∧ finrank k (Resid V) = 5040 := by
  letI := (generic_galois hx hg).1
  letI : FiniteDimensional k (labelField k z) := finite_of_finrank_pos (by rw [hd];decide)
  obtain ⟨he,hs⟩ := hb.saturated (labelField k z) (by rw [hd];exact (generic_degree hx hg).1)
  refine ⟨he.trans hd,hs,?_⟩
  rw [hs,IntermediateField.finrank_top'] at hd
  exact hd

include hl hz in
theorem compatible_permutations :
    ∃ σ : Perm Label ≃* (M ≃ₐ[K] M), (∀ g i, σ g (x i) = x (g i)) ∧
      ∀ (g : Perm Label) (τ : Resid V ≃ₐ[k] Resid V), (∀ i, τ (z i) = z (g i)) →
        ∀ w u, Reduces V w u → Reduces V (σ g w) (τ u) := by
  obtain ⟨hM,hs,hR⟩ := saturated_roots hx hg hb hd
  letI := (generic_galois hx hg).1
  letI : FiniteDimensional k (Resid V) := finite_of_finrank_pos (by rw [hR];decide)
  obtain ⟨σ,hσ⟩ := (generic_degree hx hg).2 hM
  refine ⟨σ,hσ,fun g τ hτ _ _ hw => ?_⟩
  apply hb.on_generators hl (σ g) τ (by rw [hM,hR]) hz _ hs hw
  intro i
  rw [hσ,hτ]
  exact hz _

end Septic.HasseWitt
