import Septic.SimpleStage
import Septic.MovingSum

/-! Записка 49, §6. Условие на гессиан и непостоянство суммы
теперь проверяются для одного и того же выбора меток. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 650000 in
theorem septic_simple_sums (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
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
          ∃ h : Prepared D x ((stageField L E).val ∘ t) U W z, MovingSums k h.regular hx := by
  intro K L
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  constructor
  · intro H
    obtain ⟨E,s,π,D,t,hπ,hd,_,_,⟨hp,hin,hm,hr,U,W,z,hz⟩,hs⟩ :=
      (septic_simple_pencil hi hx ht).mp H
    let M := stageField L E
    letI := stage_galois L s.tower.le
    letI := oriented_stage_galois hi ht s.tower.le
    letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let j := M.val.restrictScalars k
    have hc : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hp
    have h : Prepared (D.map j) x (M.val ∘ t) U W z := hz
    exact ⟨E,s,π,t,hπ,hp,hin,hr,hs,D.map j,U,W,z,(D.equivMap j).trdeg_eq.symm.trans hd,
      fun i => ⟨_,hm i,rfl⟩,h,h.all_sums hi hx hc ρ y hρ rfl s⟩
  · rintro ⟨E,s,π,t,hπ,hp,hin,hr,_⟩
    exact (tower_iff_rank_one ρ y hρ hj (oriented_fg k a b c x)
      (oriented_trdeg hi ht x)).mpr ⟨E,s,π,t,hπ,hp,hin,hr⟩

end Septic
