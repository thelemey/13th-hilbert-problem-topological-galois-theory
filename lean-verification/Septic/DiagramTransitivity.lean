import Septic.DiagramConjugacy
import Septic.TensorPair

/-! Записка 47, лемма 4. Транзитивность над полем свободных
правых меток, даже когда поле левых меток алгебраически замкнуто. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

variable [CharZero E] [CharZero M] [IsAlgClosed M]

theorem DiagramAt.conjugate (h : DiagramAt x T A) (g : DiagramAt x T B)
    (ht : IsTranscendenceBasis E T) (hm : ∀ i, x i ∈ Set.range (algebraMap E M))
    (hx : Function.Injective x) :
    ∃ σ : M ≃ₐ[adjoin E (Set.range T)] M, ∀ i l, σ (A i l) = B i l := by
  have hb := g.basis hm ht
  obtain ⟨σ,hσ⟩ := extend_between_bases (h.basis hm ht) hb
  have he := parameters_determine h g σ.toRingEquiv hσ
  have hu (i) : σ (x i) = x i := by
    obtain ⟨u,hu⟩ := hm i
    rw [← hu,σ.commutes]
  have hp (i) : atPair B (x i) (σ (T i)) = 0 := by
    have hh := atPair_map σ.toRingEquiv.toRingHom A (x i) (T i)
    rw [he,h.pairs,map_zero] at hh
    change atPair B (σ (x i)) (σ (T i)) = 0 at hh
    rwa [hu] at hh
  obtain ⟨τ,hτ⟩ := g.align hb.1 hm hx hp
  let e := σ.toRingEquiv.trans τ.toRingEquiv
  have hc (a : E) : e (algebraMap E M a) = algebraMap E M a := by
    change τ (σ _) = _
    rw [σ.commutes]
    exact τ.commutes (algebraMap (omitParameter E B 6) (branchBase E B)
      (algebraMap E (omitParameter E B 6) a))
  have hs : ∀ a ∈ Set.range T, e.toRingHom a = RingHom.id M a := by
    rintro _ ⟨i,rfl⟩
    exact hτ i
  have hf : ∀ a : adjoin E (Set.range T), e a = (a : M) :=
    tensor_eq_on_adjoin e.toRingHom (RingHom.id M) (F := E) hc hs
  have hg := parameters_determine g g τ.toRingEquiv (fixed_parameters τ)
  refine ⟨AlgEquiv.ofRingEquiv (f := e) hf,fun i l => ?_⟩
  have h₁ : σ (A i l) = B i l := congrFun (congrFun he i) l
  have h₂ : τ (B i l) = B i l := congrFun (congrFun hg i) l
  exact (congrArg τ h₁).trans h₂

theorem RegularPencil.transitive (h : RegularPencil x T U W z)
    (ht : IsTranscendenceBasis E T) (hm : ∀ i, x i ∈ Set.range (algebraMap E M))
    (hx : Function.Injective x) (i l : Fin 3) :
    ∃ σ : M ≃ₐ[adjoin E (Set.range T)] M, σ (z i) = z l := by
  obtain ⟨σ,hσ⟩ := (h.diagram i).conjugate (h.diagram l) ht hm hx
  exact ⟨σ,by simpa [member,h.left.second,h.right.second] using hσ 2 2⟩

end Septic.Diagram
