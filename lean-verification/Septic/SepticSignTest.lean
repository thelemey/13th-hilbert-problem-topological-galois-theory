import Septic.NormalSign
import Septic.SepticSpeeds
import Septic.SignSuffices

/-! Записка 48, теорема 1. Эквивалентность на исходной септике
с независимыми коэффициентами. Квантор по правой семёрке в
критерии отсутствует. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

set_option maxHeartbeats 850000 in
theorem septic_sign_test (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ SignStage L (labelIn K x) := by
  intro K L
  refine ⟨fun H => ?_,septic_of_sign hi hx ht⟩
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨E,f,π,t,hπ,hpt,_,hr,U,W,z,p,q,u,v,h,hp,hc,hu⟩ := septic_speeds hi hx ht H
  letI := stage_galois L f.tower.le
  letI := oriented_stage_galois hi ht f.tower.le
  let M := stageField L E
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hpt
  have hb := f.label_stage π h he
  have hr' : crossRank k (M.val ∘ t) = 1 :=
    (crossRank_map (IsScalarTower.toAlgHom k M Ω) t).trans hr
  obtain ⟨F,r,_,hf,_,_,_,_,hw⟩ := normal_sign_stage ρ y hρ hb (h.matrix_over he 0)
    (h.diagram 0) (smooth_diagram (h.denominators 0).1) hp hc hu hj rfl hr'
  obtain ⟨τ,hτ⟩ := stage_action ρ y hρ hf.tower.le hf.inter
  letI := stage_galois L hf.tower.le
  letI := oriented_stage_galois hi ht hf.tower.le
  refine ⟨F,hf,τ,hτ,inferInstance,?_⟩
  have hk := hf.tower.trdeg.trans (oriented_trdeg hi ht x)
  exact sign_ambient τ (x := stageValue L F ∘ y) hτ (stage_injective F hj) hk
    (stageField L F).val hw.values hw.distinct hw.three hw.full one_ne_zero
    (fun i => (one_mul _).symm) hw.one

end Septic
