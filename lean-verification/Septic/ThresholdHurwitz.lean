import Septic.ThresholdFiber

/-! Записка 53. Сумма по конечному множеству мест наверху вместо повторного суммирования по слоям. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]

noncomputable def excess (D : IntermediateField k M) (w : Place k M) : ℤ :=
  (Nat.card (Ninety.inertia D w) : ℤ) - 1

omit [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M] in
theorem excess_nonneg [Finite (Aut D)] (w : Place k M) : 0 ≤ excess D w := by
  have hh : 0 < Nat.card (Ninety.inertia D w) := Nat.card_pos
  unfold excess
  omega

structure Ramification (D : IntermediateField k M)
    (S : Finset (Valuation D ℤᵐ⁰)) (T : Valuation D ℤᵐ⁰ → Finset (Place k M)) : Prop where
  valid : ∀ v ∈ S, CurvePlace k v
  fiber : ∀ v ∈ S, ∀ w : Place k M, w ∈ T v ↔ AbovePlace v w.val
  support : ∀ w, excess D w ≠ 0 → w ∈ S.biUnion T
  formula : 2 * (gapGenus k M:ℤ) - 2 =
    (finrank D M:ℤ) * (2 * (gapGenus k D:ℤ) - 2) + ∑ v ∈ S, ∑ w ∈ T v, excess D w

theorem ramification (h : CurveField k M) (hc : CurveField k D) :
    ∃ S T, Ramification D S T := by
  obtain ⟨d,hd⟩ := hc.derivation
  obtain ⟨δ,he⟩ := ConstantCurve.extend_curve_derivation hc h D.val d
  have hδ : δ ≠ 0 := by
    obtain ⟨t,_,ht⟩ := moving_transcendental hd
    intro hz
    have hh := he t
    rw [hz,Derivation.zero_apply] at hh
    exact ht ((map_eq_zero_iff _ D.val.injective).mp hh.symm)
  obtain ⟨S,T,hs,hT,hr,hh⟩ := hc.hurwitz_formula h hd hδ he
  let R (v) : Finset (Place k M) := (T v).subtype (CurvePlace k)
  have hf (v) (hv : CurvePlace k v) (w : Place k M) : w ∈ R v ↔ AbovePlace v w.val := by
    unfold R
    rw [Finset.mem_subtype,hT v hv]
    exact and_iff_right w.property
  refine ⟨S,R,hs,fun v hv => hf v (hs v hv),?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,ha⟩ := hc.restrict_place h D.val w.property
    have hn : ramIndex v w.val ≠ 1 := by
      rw [ram_order h hc hv ha]
      exact fun he => hw (sub_eq_zero.mpr he)
    exact mem_biUnion.mpr ⟨v,hr v hv _ w.property ha hn,(hf v hv _).mpr ha⟩
  rw [hh]
  congr 1
  apply sum_congr rfl
  intro v hv
  have h₀ := hs v hv
  symm
  refine sum_bij (fun w _ => w.val) (fun w hw => (hT v h₀ _).mpr
    ⟨w.property,(hf v h₀ w).mp hw⟩) (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro u hu
    obtain ⟨hu',ha⟩ := (hT v h₀ u).mp hu
    exact ⟨⟨u,hu'⟩,(hf v h₀ _).mpr ha,rfl⟩
  · intro w hw
    rw [excess,ram_order h hc h₀ ((hf v h₀ w).mp hw)]

end Septic.Threshold
