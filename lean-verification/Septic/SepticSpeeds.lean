import Septic.SpeedDiagram
import Septic.SepticLabels

/-! Записка 48. Необходимость условия полноты на исходной
септике. Вспомогательные точки пока лежат в общем замыкании. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}


set_option maxHeartbeats 850000 in
theorem septic_speeds (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L → ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (t : Label → stageField L E),
        PermutesSeven π (stageValue L E ∘ labelIn K x) ∧ PermutesSeven π t ∧
        Function.Injective t ∧ crossRank k t = 1 ∧
        let w := (stageField L E).val ∘ t
        ∃ (U W : Form Ω) (z : Row Ω) (p q u v : Ω), RegularPencil x w U W z ∧
          StrongArrows k x w (member U W (z 0)) p q ∧
          CriticalPairData (chart (transpose (member U W (z 0)))) u v ∧ u ≠ v := by
  intro K L
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  have hk : Algebra.trdeg k K = 3 := oriented_trdeg hi ht x
  rw [tower_iff_curve_field ρ y hρ hj (oriented_fg k a b c x) hk]
  rintro ⟨E,s,π,hπ,D,hd,hs,hf⟩
  let M := stageField L E
  letI := stage_galois L s.tower.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hm : Algebra.trdeg k M = 3 := trdeg_algebraic_three (s.tower.trdeg.trans hk)
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := algebraic_after_three hm ht
  let Y := stageValue L E ∘ y
  have hp (i) : ![a,b,c] i ∈ Set.range (algebraMap M Ω) := by
    have ha : ![a,b,c] i ∈ E := s.tower.le (coeff_le_oriented k a b c x
      (subset_adjoin k _ (Set.mem_range_self i)))
    exact ⟨algebraMap E M ⟨_,ha⟩,rfl⟩
  obtain ⟨_,_,_,ha,hb⟩ := recover_labels (y := Y) hi hx hp
  have H := curve_freedom_of_action π hπ (stage_injective E hj) hd hs hf
  obtain ⟨t,⟨htπ,hti,htm,htr,U,W,z,hz⟩,δ,hδ⟩ := H.speed_choice Ω ha hb hm hd
  let j := IsScalarTower.toAlgHom k M Ω
  have hh : Prepared (D.map j) x (j ∘ t) U W z := hz
  have hd' := (D.equivMap j).trdeg_eq.symm.trans hd
  obtain ⟨p,q,hpq⟩ := Prepared.strong hh hd' ht (fun i => ⟨_,htm i,rfl⟩) (j.injective.comp hti)
    (ambient_realizes j (realizes_constants π htπ)) δ hδ 0
  obtain ⟨u,v,hc,_,huv⟩ := independent_critical (hh.relative.r 0)
  exact ⟨E,s,π,t,hπ,htπ,hti,htr,U,W,z,p,q,u,v,hh.regular,hpq,hc,sub_ne_zero.mp
    (moving_distinct huv)⟩

end Septic
