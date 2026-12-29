import Septic.SimpleChoice
import Septic.SepticPencil

/-! Записки 47 и 49. Одновременный выбор регулярного пучка
и правой семёрки с простым гессианом над Ω. -/
namespace Septic
open IntermediateField Diagram
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

def SimpleStage {K : IntermediateField k Ω} (L : IntermediateField K Ω) (y : Label → L) :=
  ∃ E : IntermediateField k Ω, FullStage L E ∧
    ∃ (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
      (D : IntermediateField k (stageField L E)) (t : Label → stageField L E),
      PermutesSeven π (stageValue L E ∘ y) ∧ Algebra.trdeg k D = 1 ∧
      (∀ g : A7, ∀ z ∈ D, π g z ∈ D) ∧ (∀ g : A7, (∀ z ∈ D, π g z = z) → g = 1) ∧
      letI : IsScalarTower k (stageField L E) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
      GoodChoice Ω π D (stageValue L E ∘ y) t ∧ SimpleHessian ((stageField L E).val ∘ t)

set_option maxHeartbeats 600000 in
theorem septic_simple_pencil (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    SolvableByTower K L ↔ SimpleStage L (labelIn K x) := by
  intro K L
  let y := labelIn K x
  obtain ⟨_,hg,ρ,hρ⟩ := septic_group hi hx ht
  have hj : Function.Injective y := fun _ _ he => hx.inj (congrArg L.val he)
  have hk : Algebra.trdeg k K = 3 := oriented_trdeg hi ht x
  rw [tower_iff_curve_field ρ y hρ hj (oriented_fg k a b c x) hk]
  constructor
  · rintro ⟨E,s,π,hπ,D,hd,hs,hf⟩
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
    obtain ⟨t,h⟩ := H.simple_choice Ω ha hb hm hd
    exact ⟨E,s,π,D,t,hπ,hd,hs,hf,h⟩
  · rintro ⟨E,s,π,D,t,hπ,hd,hs,hf,_⟩
    exact ⟨E,s,π,hπ,D,hd,hs,hf⟩

end Septic
