import Septic.StrongMarks
import Septic.SepticIndependentMarks
import Septic.RankedExample

/-! Записка 49, теорема 2 и предложение 3. Одна диаграмма
одновременно удовлетворяет усиленной независимости для всех пар. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 650000 in
theorem septic_strong_marks (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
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
              StrongMarks k h.regular hx := by
  intro K L
  refine (septic_independent_marks hi hx ht).trans ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv⟩
    refine ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,?_⟩
    obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
    let M := stageField L E
    letI := stage_galois L s.tower.le
    letI := oriented_stage_galois hi ht s.tower.le
    have hc : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hp
    exact h.strong_marks hx ht hc ρ (labelIn K x) hρ rfl s hv
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv,_⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,hv⟩

namespace Control
open scoped IntermediateField

theorem septic_strong_control (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    ∃ P : Polynomial k, P.natDegree ≤ 13 ∧
      let t := polynomialLabels P x
      ConjugatePairs (orientedBase k a b c x) x t ∧ Function.Injective t ∧
      crossRank k t = 3 ∧ SimpleHessian t ∧
        ∃ (U W : Form Ω) (z : Row Ω) (h : Prepared k⟮a⟯ x t U W z),
          AlgebraicIndependent k (familyJ U W z) ∧ MovingSums k h.regular hx ∧
            IndependentMarks k h.regular hx ∧ Arrows k x t U W z ∧ StrongMarks k h.regular hx := by
  obtain ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha⟩ := septic_ranked_control hi hx ht
  refine ⟨P,hP,hc,hin,hr,hs,U,W,z,h,hj,hu,hv,ha,?_⟩
  let K := orientedBase k a b c x
  let L := septicField k a b c x
  obtain ⟨_,hgalois,ρ,hρ⟩ := septic_group hi hx ht
  letI := oriented_stage_galois (x := x) hi ht le_rfl
  have he : FullStage L K := ⟨.refl,inf_eq_left.mpr (base_le L)⟩
  exact h.strong_marks hx ht hc ρ (labelIn K x) hρ rfl he hv

end Control
end Septic
