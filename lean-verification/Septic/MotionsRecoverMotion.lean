import Septic.MotionsMatrixBase
import Septic.SectionAutomorphism

/-! Записка 61. §6. Действие на исходном поле определяется его ограничением на малую модель и на константы. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L k E M I J : Type} [Field L] [Field k] [Field E] [Field M]
    [Algebra L E] [Algebra k E] [Algebra L M] [Algebra k M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M]
    {A : I × J → k} {z : I → M}
variable {K : Type} [Field K] [Algebra K k] [Algebra K L] [Algebra K M]
    [IsScalarTower K k M]

theorem recover_motion (hg : adjoin k (Set.range (algebraMap L E)) = ⊤)
    (ha : IsTranscendenceBasis K A)
    {u : E ≃ₐ[k] E} {s : L ≃ₐ[K] L}
    (hs : ∀ a, u (algebraMap L E a) = algebraMap L E (s a)) (τ : M ≃+* M)
    (ht : ∀ a, τ (algebraMap L M a) = algebraMap L M (s a))
    (hf : ∀ b : M, IsAlgebraic (cutBase K (algebraMap k M ∘ A)) b → τ b = b)
    (b : E) : τ (algebraMap E M b) = algebraMap E M (u b) := by
  let r := τ.toRingHom.comp (algebraMap E M)
  let t := (algebraMap E M).comp u.toRingEquiv.toRingHom
  have he (a : k) : r (algebraMap k E a) = t (algebraMap k E a) := by
    change τ (algebraMap E M _) = algebraMap E M (u _)
    rw [u.commutes,← IsScalarTower.algebraMap_apply k E M]
    exact hf _ (cutBase_algebraic ha a)
  have hl (a : E) (h : a ∈ Set.range (algebraMap L E)) : r a = t a := by
    obtain ⟨l,rfl⟩ := h
    change τ (algebraMap E M _) = algebraMap E M (u _)
    rw [hs,← IsScalarTower.algebraMap_apply L E M,← IsScalarTower.algebraMap_apply L E M,ht]
  exact tensor_eq_on_adjoin r t he hl (⟨b,by rw [hg];trivial⟩ :
    adjoin k (Set.range (algebraMap L E)))

end Septic.Motions
