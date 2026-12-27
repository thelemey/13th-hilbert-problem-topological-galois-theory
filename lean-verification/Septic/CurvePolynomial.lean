import Septic.CurveCriterion
import Septic.SepticWedge

/-! Записка 39, §5. Один многочлен одновременно зануляет
все вторые внешние произведения на этапе с полем кривой. -/
namespace Septic
open Polynomial IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k M] [Algebra E M]

theorem curve_pair_zero [CharZero M] (D : IntermediateField k M) (hd : Algebra.trdeg k D = 1)
    {v : Label → M} (hv : ∀ i, v i ∈ D) (u : Fin 2 → Label) : wedge k (v ∘ u) = 0 := by
  apply (wedge_zero_iff_dependent k _).mpr
  intro hi
  let w (i : Fin 2) : D := ⟨v (u i),hv _⟩
  have he : AlgebraicIndependent k w := AlgebraicIndependent.of_comp D.val hi
  have hc := he.cardinalMk_le_trdeg
  rw [hd,Cardinal.mk_fin] at hc
  norm_num at hc

theorem curve_polynomial [CharZero E] [CharZero M] [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M} (hπ : PermutesSeven π x)
    (hx : Function.Injective x) (h : CurveAt k π) :
    ∃ P : E[X], 0 < P.natDegree ∧ P.natDegree < 7 ∧
      ∀ u : Fin 2 → Label, wedge k ((fun i => aeval (x i) P) ∘ u) = 0 := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨D,hd,hs,hf⟩ := h
  obtain ⟨z,hz,hfix,hmove,_⟩ := centered_stabilizer π D hs hf 0
  obtain ⟨P,hp,hl,he⟩ := polynomial_of_stabilizer π hπ hx 0 hfix hmove
  refine ⟨P,hp,hl,curve_pair_zero D hd ?_⟩
  intro i
  obtain ⟨g,hg⟩ := moveLabel 0 i
  rw [← hg,← hπ g 0,aeval_algHom_apply,he]
  exact hs g z hz

end Septic
