import Septic.ProjectorSpan
import Septic.TopPullback

/-! Записка 41, §11. Совместимость с расширением базы на всей
оболочке форм. Переносы троек можно выбрать независимо. -/
namespace Septic
open Module

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3)
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)

variable {F P : Type} [Field F] [Field P] [Algebra k F] [Algebra F P] [Algebra k P]
    [Algebra E F] [Algebra E P] [Algebra M P] [IsScalarTower k F P] [IsScalarTower k M P]
    [IsScalarTower E M P] [IsScalarTower E F P] [CharZero P] [Algebra.IsAlgebraic F P]
    (ht' : Algebra.trdeg k F = 3) (τ : A7 ≃* (P ≃ₐ[F] P))
    (hτ : ∀ g a, τ g (algebraMap M P a) = algebraMap M P (ρ g a))
    {T : (Fin 3 → Label) → Module.End E (Forms k M 3)} (hT : Transports ρ u T)
    {S : (Fin 3 → Label) → Module.End F (Forms k P 3)} (hS : Transports τ u S)

include ht ht' hτ hT hS in
theorem projector_base (f : Forms k M 3 →ₗ[M] Forms k P 3)
    (hf : ∀ y : Fin 3 → M, f (wedge k y) = wedge k (algebraMap M P ∘ y))
    {w : Forms k M 3} (hw : w ∈ orbitSpan k ρ u) :
    f w ∈ orbitSpan k τ u ∧ f (projector u T w) = projector u S (f w) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y,hy,rfl⟩
    let z := algebraMap M P ∘ y
    have hz : PermutesSeven τ z := by
      intro g i
      simp only [z,Function.comp_apply,hτ,hy g]
    have hc : algebraMap M P ∘ centerSeven y = centerSeven z := by
      funext i
      simp only [z,Function.comp_apply,centerSeven,meanSeven,map_sub,map_mul,
        map_inv₀,map_ofNat,map_sum]
    rw [projector_apply ht ρ u hT hy,hf,hf]
    refine ⟨Submodule.subset_span ⟨z,hz,rfl⟩,?_⟩
    change wedge k ((algebraMap M P ∘ centerSeven y) ∘ u) = projector u S (wedge k (z ∘ u))
    rw [hc,projector_apply ht' τ u hS hz]
  · simp
  · intro a b _ _ ha hb
    rw [map_add,map_add,map_add,map_add,ha.2,hb.2]
    exact ⟨(orbitSpan k τ u).add_mem ha.1 hb.1,rfl⟩
  · intro c a _ ha
    have he (v : Forms k M 3) : f (c • v) = algebraMap E F c • f v := by
      rw [← IsScalarTower.algebraMap_smul M,map_smul,
        ← IsScalarTower.algebraMap_smul P,← IsScalarTower.algebraMap_smul P (algebraMap E F c),
        ← IsScalarTower.algebraMap_apply E M P,← IsScalarTower.algebraMap_apply E F P]
    rw [he,map_smul,he,map_smul,ha.2]
    exact ⟨(orbitSpan k τ u).smul_mem _ ha.1,rfl⟩

end Septic
