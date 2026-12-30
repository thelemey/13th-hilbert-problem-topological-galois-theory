import Septic.MotionsEliminate
import Septic.CurveCriterion

/-! Записка 61. §7. Подстановка над полем этапа с семью различными значениями из общего поля кривой. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {E : Type} [Field E] [Algebra E M] {x : Label → M} {U g : E[X]}

theorem from_curve [CharZero E] [CharZero M] [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (h : CurveAt k π) :
    ∃ (U : E[X]) (D : IntermediateField k M), 0 < U.natDegree ∧ U.natDegree < 7 ∧
      Function.Injective (labels x U) ∧ Algebra.trdeg k D = 1 ∧ ∀ l, labels x U l ∈ D := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨D,hd,hs,hf⟩ := h
  obtain ⟨z,hz,hfix,hmove,_⟩ := centered_stabilizer π D hs hf 0
  obtain ⟨U,hp,hl,he⟩ := polynomial_of_stabilizer π hπ hx 0 hfix hmove
  have hi := separates (show Realizes E x from fun g => ⟨π g,hπ g⟩) hx hp hl
  refine ⟨U,D,hp,hl,hi,hd,?_⟩
  intro l
  obtain ⟨g,hg⟩ := moveLabel 0 l
  rw [labels,← hg,← hπ g 0,aeval_algHom_apply,he]
  exact hs g z hz

theorem labels_map {Ω : Type} [Field Ω] [Algebra E Ω] (j : M →ₐ[E] Ω)
    (x : Label → M) (P : E[X]) :
    labels (j ∘ x) P = j ∘ labels x P :=
  funext fun _ => aeval_algHom_apply _ _ _

theorem mapped_curve [Algebra k E] [IsScalarTower k E M]
    {Ω : Type} [Field Ω] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]
    (j : M →ₐ[E] Ω) (hi : Function.Injective (labels x U))
    (hd : Algebra.trdeg k D = 1) (hm : ∀ l, labels x U l ∈ D) :
    Function.Injective (labels (j ∘ x) U) ∧
    ∃ T : IntermediateField k Ω, Algebra.trdeg k T = 1 ∧ ∀ l, labels (j ∘ x) U l ∈ T := by
  rw [labels_map]
  let e := j.restrictScalars k
  exact ⟨j.injective.comp hi,D.map e,(D.equivMap e).trdeg_eq.symm.trans hd,
    fun l => ⟨_,hm l,rfl⟩⟩

end Septic.Motions
