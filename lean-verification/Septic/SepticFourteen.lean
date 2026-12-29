import Septic.MarkedGenus
import Septic.SepticOrbits

/-! Записка 49. Оценка рода снизу числом 14 при наличии
башни и в контрольном примере. Дополнительное слагаемое g(B)
и разложение якобиана в эти утверждения не включены. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 650000 in
theorem septic_genus_fourteen (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧
        SimpleHessian ((stageField L E).val ∘ t) ∧
        ∃ (D : IntermediateField k Ω) (U W : Form Ω) (z : Row Ω),
          Algebra.trdeg k D = 1 ∧ (∀ i, (t i : Ω) ∈ D) ∧
          ∃ h : Prepared D x ((stageField L E).val ∘ t) U W z,
            MovingSums k h.regular hx ∧ IndependentMarks k h.regular hx ∧
              GenusFourteen k h.regular hx := by
  intro K L
  refine (septic_full_orbits hi hx ht).trans ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,ho⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,h.genus_fourteen hx ht ho⟩
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,hg⟩
    refine ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,?_⟩
    intro i l hil
    obtain ⟨p,q,P,Q,hP,hQ,ho,_⟩ := hg i l hil
    exact ⟨p,q,P,Q,hP,hQ,ho⟩

namespace Control
open scoped IntermediateField

theorem septic_control_genus (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧
      let t := polynomialLabels P x
      ConjugatePairs (orientedBase k a b c x) x t ∧ Function.Injective t ∧
      crossRank k t = 3 ∧ SimpleHessian t ∧
        ∃ (U W : Form Ω) (z : Row Ω) (h : Prepared k⟮a⟯ x t U W z),
          AlgebraicIndependent k (familyJ U W z) ∧ MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ Arrows k x t U W z ∧ GenusFourteen k h.regular hx := by
  obtain ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,ho⟩ := septic_control_orbits hi hx ht
  exact ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,h.genus_fourteen hx ht ho⟩

end Control
end Septic
