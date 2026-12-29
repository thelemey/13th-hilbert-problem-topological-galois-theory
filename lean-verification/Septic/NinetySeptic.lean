import Septic.NinetyStep
import Septic.SepticGroup
import Septic.RadicalStage
import Septic.ComplexAttained

/-! Записка 52. Верхняя граница теоремы 1 для общей септики над комплексными числами. -/
namespace Septic.Ninety
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem enough_complex_constants : ℵ₀ ≤ Algebra.trdeg ℚ ℂ := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.cantor _
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hb Cardinal.mk_le_aleph0 hc
  rw [← hb.cardinalMk_eq_trdeg,← he]
  exact hc.le

theorem septic_upper [Algebra ℚ k] (hk : ℵ₀ ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ Step k α := by
  intro K L
  obtain ⟨_,_,α,hα⟩ := septic_group hi hx ht
  exact ⟨α,hα,step α hk (finite_stage_fg L (oriented_fg k a b c x))⟩

theorem complex_upper [Algebra ℂ Ω] (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ α : A7 ≃* (L ≃ₐ[K] L), PermutesSeven α (labelIn K x) ∧ Step ℂ α :=
  septic_upper enough_complex_constants hi hx ht

end Septic.Ninety
