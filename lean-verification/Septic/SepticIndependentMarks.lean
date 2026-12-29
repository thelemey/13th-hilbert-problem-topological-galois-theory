import Septic.SepticSimpleSums
import Septic.IndependentMarks
import Septic.RankTransport

/-! Записка 49, §§5–7. Для общей септики при существовании башни
получаем независимость семи точек по модулю постоянных на каждой
из двух фиксированных кубик для любой пары модулей. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 650000 in
theorem septic_independent_marks (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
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
            MovingSums k h.regular hx ∧ IndependentMarks k h.regular hx := by
  intro K L
  refine (septic_simple_sums hi hx ht).trans ?_
  constructor
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu⟩
    refine ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,?_⟩
    obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
    let M := stageField L E
    letI := stage_galois L s.tower.le
    letI := oriented_stage_galois hi ht s.tower.le
    letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let j := M.val.restrictScalars k
    have hc : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hp
    have hn : crossRank k (j ∘ t) ≠ 0 := by rw [crossRank_map,hr]; exact one_ne_zero
    exact h.independent_marks hi hx ht hs (Or.inl ⟨hm,hn⟩) hc ρ (labelIn K x) hρ rfl s
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu,_⟩
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D,U,W,z,hd,hm,h,hu⟩

end Septic
