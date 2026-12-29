import Septic.PairGenus
import Septic.SepticRelativeBounds

/-! Записка 49, теорема 2. Обе оценки для каждой пары в общей
септике через род исходной постоянной кривой. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 950000 in
theorem septic_base_genus (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧
        SimpleHessian ((stageField L E).val ∘ t) ∧
        ∃ (D : IntermediateField k Ω) (U W : Form Ω) (z : Row Ω),
          D.FG ∧ Algebra.trdeg k D = 1 ∧ (∀ i, (t i : Ω) ∈ D) ∧
          ∃ h : Prepared D x ((stageField L E).val ∘ t) U W z, MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ BaseEstimates D h.regular hx := by
  intro K L
  refine (septic_relative_bounds hi hx ht).trans ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hfg,hd,hm,h,hu,hv,he⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hfg,hd,hm,h,hu,hv,
      h.base_estimates hx ⟨top_fg hfg,hd⟩ he⟩
  rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hfg,hd,hm,h,hu,hv,he⟩
  refine ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hfg,hd,hm,h,hu,hv,?_⟩
  intro i l hil
  obtain ⟨p,q,P,Q,hP,hQ,hg,hR,hA,he',hK⟩ := he i l hil
  refine ⟨p,q,P,Q,hP,hQ,hg,hR,hA,?_⟩
  intro K' hf hl
  rw [he']
  exact hK K' hf hl

end Septic
