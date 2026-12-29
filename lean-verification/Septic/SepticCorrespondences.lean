import Septic.CommonCorrespondences
import Septic.ControlFibers

/-! Записка 49, теорема 2 и предложение 3. Построения соответствиями для трёх
геометрических слоёв общей септики и контрольного примера. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 950000 in
theorem septic_correspondences (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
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
            IndependentMarks k h.regular hx ∧ CommonCorrespondences L E D h.regular hx := by
  intro K L
  refine Iff.trans (septic_fiber_genus hi hx ht) ?_
  constructor
  · rintro ⟨E,hE,π,t,hx',ht',hin,hr,hH,D,U,W,z,hD,hd,hm,h,hu,hv,hc⟩
    exact ⟨E,hE,π,t,hx',ht',hin,hr,hH,D,U,W,z,hD,hd,hm,h,hu,hv,h.common_correspondences hx ht hd hD hc⟩
  rintro ⟨E,hE,π,t,hx',ht',hin,hr,hH,D,U,W,z,hD,hd,hm,h,hu,hv,hc⟩
  exact ⟨E,hE,π,t,hx',ht',hin,hr,hH,D,U,W,z,hD,hd,hm,h,hu,hv,hc.fiber⟩

namespace Control
open scoped IntermediateField

theorem septic_control_correspondences (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧
      let t := polynomialLabels P x
      ConjugatePairs (orientedBase k a b c x) x t ∧ Function.Injective t ∧
      crossRank k t = 3 ∧ SimpleHessian t ∧
        ∃ (U W : Form Ω) (z : Row Ω) (h : Prepared k⟮a⟯ x t U W z),
          AlgebraicIndependent k (familyJ U W z) ∧ MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ Arrows k x t U W z ∧ CommonCorrespondences (septicField k a b c x) (orientedBase k a b c x) k⟮a⟯ h.regular hx := by
  obtain ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,ho⟩ := septic_control_fibers hi hx ht
  have hd : Algebra.trdeg k k⟮a⟯ = 1 := trdeg_singleton (show Transcendental k a from hi.transcendental 0)
  have hfg : k⟮a⟯.FG := fg_adjoin_of_finite (Set.finite_singleton _)
  exact ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,h.common_correspondences hx ht hd hfg ho⟩

end Control
end Septic
