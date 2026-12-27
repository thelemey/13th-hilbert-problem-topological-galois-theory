import Septic.CurveAfterDrop

/-! Записки 02, 39, 41. Разрешимость равносильна существованию
допустимого полного этапа с точным полем кривой. В прямом направлении
можно заранее назначить любой непостоянный внешний параметр. -/
namespace Septic
open IntermediateField

def CurveAt {E M : Type} [Field E] [Field M] [Algebra E M]
    (k : Type) [Field k] [Algebra k M] (π : A7 ≃* (M ≃ₐ[E] M)) : Prop :=
  ∃ D : IntermediateField k M, Algebra.trdeg k D = 1 ∧
    (∀ g : A7, ∀ z ∈ D, π g z ∈ D) ∧ (∀ g : A7, (∀ z ∈ D, π g z = z) → g = 1)

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hx : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3)

include hρ hx hf ht in
theorem external_of_solution {h : K} (hh : Transcendental k h) (s : SolvableByTower K L) :
    ∃ (E : IntermediateField k Ω) (t : Tower K E), E ⊓ L.restrictScalars k = K ∧
      ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
        PermutesSeven π (stageValue L E ∘ x) ∧ ExternalCurve k π (inclusion t.le h) := by
  obtain ⟨B,t,hm⟩ := (solvable_iff_one_label ρ x hρ hx 0).mp s
  obtain ⟨E,v,hi,hd⟩ := first_stage_drop (L := L) t (x 0).property
    (label_outside ρ x hρ hx 0) hm
  exact curve_after_drop ρ x hρ hf ht hh E v hi hd

include hρ hx hf ht in
theorem tower_iff_curve_field :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, FullStage L E ∧
      ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
        PermutesSeven π (stageValue L E ∘ x) ∧ CurveAt k π := by
  constructor
  · intro s
    letI : Algebra.Transcendental k K := by
      rw [Algebra.transcendental_iff_not_isAlgebraic,← trdeg_eq_zero_iff,ht]
      norm_num
    obtain ⟨h,hh⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
    obtain ⟨E,t,hi,π,hπ,D,hd,hs,hj,_⟩ := external_of_solution ρ x hρ hx hf ht hh s
    exact ⟨E,⟨t,hi⟩,π,hπ,D,hd,hs,hj⟩
  · rintro ⟨E,s,π,_,D,hd,hs,hj⟩
    letI := stage_galois L s.tower.le
    have hc : HasCompression k π := ⟨D,by rw [hd]; norm_num,hs,hj⟩
    have h := (drops_iff_compression π Ω).mpr hc
    exact ⟨_,s.tower.snoc (solve_of_drop ρ x hρ s.tower s.inter h),le_sup_right⟩

end Septic
