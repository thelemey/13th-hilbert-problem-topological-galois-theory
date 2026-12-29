import Septic.SepticSignTest
import Septic.ThetaTower

/-! Записка 49, §§1–3. Обе координаты нормированной диаграммы
лежат в одном и том же композите. На правой стороне переносится
именно семёрка до возведения в квадрат. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

section
variable {E M : Type} [Field E] [Field M] [Algebra k E] [Algebra E Ω] [Algebra E M]

omit [CharZero k] [IsAlgClosed k] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] in
theorem InvolutionValues.reflect (j : M →ₐ[E] Ω) {X T : Label → M}
    (h : InvolutionValues k E (j ∘ X) (fun i => (j (T i))^2)) :
    InvolutionValues k E X (fun i => T i^2) := by
  obtain ⟨a,b,c,e,d,hn,hd,h⟩ := h
  refine ⟨a,b,c,e,d,hn,hd,fun i => ?_⟩
  have hh := h i
  simp only [Function.comp_apply] at hh
  refine ⟨fun hz => hh.1 ?_,fun hz => hh.2.1 ?_, (show Function.Injective j from j.injective) ?_⟩
  · simpa only [map_add,map_mul,j.commutes,map_zero] using congrArg j hz
  · simpa only [fractional,map_sub,map_one,map_pow,map_div₀,map_add,map_mul,j.commutes,
      map_zero] using congrArg j hz
  · simpa only [fractional,map_sub,map_one,map_pow,map_div₀,map_add,map_mul,j.commutes]
      using hh.2.2
end

set_option maxHeartbeats 850000 in
theorem quarter_stage (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L → ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E)) (T : Label → stageField L E),
        let X := stageValue L E ∘ labelIn K x
        PermutesSeven π X ∧ PermutesSeven π T ∧ Function.Injective T ∧
        crossRank k T = 1 ∧ InvolutionValues k E X (fun i => T i ^ 2) := by
  intro K L H
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  obtain ⟨E,f,π,t,hπ,hpt,hti,hr,U,W,z,p,q,u,v,h,hp,hc,hu⟩ := septic_speeds hi hx ht H
  letI := stage_galois L f.tower.le
  letI := oriented_stage_galois hi ht f.tower.le
  let M := stageField L E
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : ConjugatePairs E x (M.val ∘ t) := conjugate_pairs π hπ hpt
  have hb := f.label_stage π h he
  have hr' : crossRank k (M.val ∘ t) = 1 :=
    (crossRank_map (IsScalarTower.toAlgHom k M Ω) t).trans hr
  obtain ⟨F,r,hl,hf,hp',hq',hrf,_,hw⟩ := normal_sign_stage ρ y hρ hb (h.matrix_over he 0)
    (h.diagram 0) (smooth_diagram (h.denominators 0).1) hp hc hu hj rfl hr'
  obtain ⟨τ,hτ⟩ := stage_action ρ y hρ hf.tower.le hf.inter
  have lef : E ≤ F := fun _ hz => hl ((adjoin E (Set.range z)).algebraMap_mem ⟨_,hz⟩)
  obtain ⟨w,hwτ,_,hwt,_⟩ := transfer_orbit hπ hj lef hτ hpt hti
  let N := stageField L F
  let P : F := ⟨p,hp'⟩
  let Q : F := ⟨q,hq'⟩
  let R : F := ⟨r,hrf⟩
  let j := algebraMap F N
  let T (i : Label) := j R * moving (j P) (j Q) (w i)
  have heq (i) : N.val (T i) = r * moving p q (t i : Ω) := by
    simp only [T,moving,j,map_mul,map_div₀,map_sub]
    change r * (((w i : Ω)-p)/((w i : Ω)-q)) = _
    rw [hwt]
  refine ⟨F,hf,τ,T,hτ,?_,?_,?_,?_⟩
  · intro g i
    simp only [T,moving,j,map_mul,map_div₀,map_sub]
    rw [(τ g).commutes R,(τ g).commutes P,(τ g).commutes Q,hwτ g i]
  · intro i l eq
    apply hw.distinct
    change (r * moving p q (t i : Ω))^2 = (r * moving p q (t l : Ω))^2
    rw [← heq,← heq,eq]
  · letI : IsScalarTower k N Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [← crossRank_map (IsScalarTower.toAlgHom k N Ω) T]
    exact (congrArg (crossRank k) (funext heq)).trans hw.one
  · apply InvolutionValues.reflect N.val
    change InvolutionValues k F x (fun i => N.val (T i)^2)
    simp only [heq]
    exact hw.values

end Septic
