import Septic.MotionsGaloisQuotientSection
import Septic.NinetySeptic

/-! Записка 61. §6 над комплексными числами. Точная граница через сечение проективного фактора с сохранением группы Галуа. -/
namespace Septic.Motions
open IntermediateField Polynomial Module
open scoped Classical IntermediateField
variable {K L G : Type} [Field K] [Field L] [Group G]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    {n m d : ℕ} {x : Fin n → L} {f : K[X]}

theorem Family.complex_quotient_section
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional (adjoin ℂ (Set.range (parameters f m))) K]
    (h : Family ℂ n m f) (hi : Function.Injective x) (hx : ∀ i, aeval (x i) f = 0)
    (α : G ≃* (L ≃ₐ[K] L)) (hd : 0 < d) (hl : d+1 < n) (hr : n-1-d ≤ m) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra ℂ M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower ℂ K M) (_ : IsScalarTower K L M) (_ : FiniteDimensional L M),
    ∃ D : IntermediateField K M,
      FiniteDimensional K D ∧ finrank K D = finrank L M ∧ MeetInBase K L D M ∧
      adjoin D (Set.range (algebraMap L M)) = ⊤ ∧ IsGalois D M ∧
      (∃ π : G ≃* (M ≃ₐ[D] M), ∀ g z, π g (algebraMap L M z) = algebraMap L M (α g z)) ∧
      ∃ Q : D[X], Q.Monic ∧ Q.natDegree = d ∧ Q.coeff 0 = 0 ∧
        adjoin L (Set.range (Q.map (algebraMap D M)).coeff) = ⊤ ∧
        let y := fun l => aeval (algebraMap L M (x l)) Q
        (∃ i j, y j ≠ y i) ∧ ∀ i j, y j ≠ y i → affRank ℂ y i j = n-1-d :=
  h.galois_quotient_section Ninety.enough_complex_constants hi hx α hd hl hr

end Septic.Motions
