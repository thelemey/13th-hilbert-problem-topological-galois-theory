import Septic.SepticAttained
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Записка 44, предложение 5. Над комплексными числами
гипотеза о числе независимых констант следует из несчётности. -/
namespace Septic
open IntermediateField Cardinal
open scoped IntermediateField

theorem complex_constants : 4 ≤ Algebra.trdeg ℚ ℂ := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.cantor _
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hb Cardinal.mk_le_aleph0 hc
  rw [← hb.cardinalMk_eq_trdeg,← he]
  exact (Cardinal.nat_lt_aleph0 4).le.trans hc.le

theorem complex_attained {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent ℂ ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg ℂ Ω = 3) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ p q : Ω, FiniteDimensional K K⟮p,q⟯ ∧ K⟮p,q⟯ ⊓ L = ⊥ ∧
      p ≠ q ∧ (∀ i, x i ≠ q) ∧ Function.Injective (criticalImage p q x) ∧
      crossRank ℂ (criticalImage p q x) = 2 :=
  septic_attained complex_constants hi hx ht

end Septic
