import Septic.MotionsRecoverMotion
import Septic.MotionsAmbientPower
import Septic.MotionsPointAction

/-! Записка 61. §6. Действие на полном прообразе сечения при возврате исходных констант. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField
variable {L k E M I J : Type} [Field L] [Field k] [Field E] [Field M]
    [Algebra L E] [Algebra k E] [Algebra L M] [Algebra k M] [Algebra E M]
    [IsScalarTower k E M] [IsScalarTower L E M]
    {A : I × J → k} {z : I → M}
variable {K : Type} [Field K] [Algebra K k] [Algebra K L] [Algebra K M]
    [IsScalarTower K k M]
variable {F H : Type} [Field F] [Group H] [Algebra F K] [Algebra F L] [Algebra F M]
    [IsScalarTower F K L] [IsScalarTower F K M] [IsScalarTower K L M] [IsScalarTower F L M]
    {d n e : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {T : Finset (MvPolynomial (Fin n) F)} {B : Finset (MvPolynomial T F)}
    {x : Fin n → L} {v : Fin d × T → k} {w : Fin d → M}
    {σ : H →* (E ≃ₐ[k] E)} {ρ : H →* (L ≃ₐ[K] L)}

set_option maxHeartbeats 900000 in
theorem QuotientModel.return_action [Infinite F] [CharZero M] [IsAlgClosed M] [IsAlgClosed K]
    (h : QuotientModel G i e T B) (hi : Function.Injective x) (hl : d+1+1 < n)
    (hg : adjoin k (Set.range (algebraMap L E)) = ⊤)
    (hs : ∀ s a, σ s (algebraMap L E a) = algebraMap L E (ρ s a))
    (hu : ∀ s, ∃ g : G, ∀ l, ρ s (x l) = x (g.val l))
    (hv : IsTranscendenceBasis K v) (ha : AlgebraicIndependent L (algebraMap k M ∘ v))
    (hw : PlaneCut (powerPlane d x) (algebraMap k M ∘ v) (Fin.cons 1 w))
    (hy : FullImage K (combination (powerPlane d x) (Fin.cons 1 w))) :
    let D := adjoin E (Set.range w)
    ∃ r : H →* (D ≃ₐ[k] D), (∀ s a, r s (algebraMap E D a) = algebraMap E D (σ s a)) ∧
      ∀ s j, r s (innerPoint E w j) = innerPoint E w j := by
  apply point_action σ
  intro s
  obtain ⟨g,hg'⟩ := hu s
  obtain ⟨τ,hτ,ht,hb⟩ := h.ambient_power (g:=g) hi hl ha hw hy (ρ s) hg'
  exact ⟨τ,recover_motion hg hv (hs s) τ hτ hb,ht⟩

end Septic.Motions
