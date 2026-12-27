import Septic.RatioInside
import Septic.RatioDiagonal

/-! Записка 43, §6. Один допустимый шаг степени 64 в модели
подполей Ω. Полная группа сохраняется, а нормированные радикалы
возникают как сопряжённые. -/
namespace Septic
open IntermediateField Module Curve

variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L]

set_option maxHeartbeats 700000 in
theorem ratio_step (s : FullStage L E) {x : Label → L} (hx : Function.Injective x)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hπ : PermutesSeven π (stageValue L E ∘ x))
    {a : Label → stageField L E} (ha : PermutesSeven π a)
    (hi : Function.Injective a) (hd : Algebra.trdeg k (adjoin k (Set.range a)) < 3)
    (he : Algebra.trdeg k E = 3) (hn : IndependentSquares a)
    {u : Label → Ω} (hu : ∀ i, u i ^ 2 = (a i : Ω)) :
    ∃ B : IntermediateField E Ω, finrank E B = 64 ∧
      Step E (B.restrictScalars k) ∧ FullStage L (B.restrictScalars k) ∧
      (∀ z ∈ stageField L (B.restrictScalars k), z ∈ ratioField (stageField L E) u) ∧
      ∀ σ : A7 ≃* (stageField L (B.restrictScalars k) ≃ₐ[B.restrictScalars k]
        stageField L (B.restrictScalars k)),
        PermutesSeven σ (stageValue L (B.restrictScalars k) ∘ x) →
        ∃ y : Label → stageField L (B.restrictScalars k),
          PermutesSeven σ y ∧ Function.Injective y ∧
          ∃ c : Ω, c ≠ 0 ∧ ∀ i, (y i : Ω)^2 = c * (a i : Ω) := by
  let M := stageField L E
  let T := ratioField M u
  letI := stage_galois L s.tower.le
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hh : finrank M T = 64 := six_degree hn hu
  let et := T.algebra' (R' := E)
  letI : Algebra E T := et
  letI : SMul E T := et.toSMul
  letI : IsScalarTower E M T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower E T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional M T := (radical_bound
    (ratio_equations (Fin.succEmb 6) (fun _ => 0) (a := a) (x := u) hu)).1
  have hr := ratio_spec hn hu
  obtain ⟨R,hR,hm,_,hg,⟨D,z,hD,hz,hz'⟩,τ,hτ,hy,hj⟩ :=
    ratio_diagonal π ha hi hd he hn hr (ratio_generates M u) hh
  have hs := step_inside (Ω := Ω) R D hD hz hz'
  refine ⟨inside Ω R,(inside_degree Ω R).trans hR,hs,full_inside s R hm hs,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv⟩ := stage_inside_range (L := L) R w hw
    exact hv ▸ v.property
  · intro σ hσ
    obtain ⟨y,h₁,h₂,h₃⟩ := inside_orbit hx π hπ R τ hτ hy hj σ hσ
    obtain ⟨c,hc,heq⟩ := normalized_square hr hn
    refine ⟨y,h₁,h₂,c,fun h => hc (Subtype.ext h),fun i => ?_⟩
    rw [h₃,← map_pow,heq,map_mul]
    rfl

end Septic
