import Septic.ConstantPlace
import Septic.GenusCanonical

/-! Записка 49, §7. Род не меняется при расширении алгебраически замкнутого поля констант. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {k F M K : Type} [Field k] [Field F] [Field M] [Field K]
    [Algebra k M] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    {j : M →ₐ[k] K} {x : M} {v : Valuation M ℤᵐ⁰} {w : Valuation K ℤᵐ⁰}
    {d : Derivation k M M} {D : Derivation F K K}
    [CharZero k] [CharZero M] [CharZero K] [IsAlgClosed k] [IsAlgClosed F]
    (h : CurveField k M) (hK : CurveField F K)
    (gen : adjoin F (Set.range j) = ⊤)
    (ht : ∀ a : M, Transcendental k a → Transcendental F (j a))
include h hK gen ht

omit gen ht [CharZero k] in
theorem CurveField.constant_term (hd : d ≠ 0) (hD : D ≠ 0)
    (hx : Transcendental k x) (hv : CurvePlace k v) (hw : CurvePlace F w)
    (he : ∀ a, placeOrder w (j a) = placeOrder v a) :
    ramificationTerm D (j x) w = ramificationTerm d x v := by
  by_cases hn : placeOrder v x < 0
  · rw [h.pole_term hv hd hn,hK.pole_term hw hD ((he x).trans_lt hn)]
    simp only [poleOrder,he]
  have hi : v x ≤ 1 := le_of_not_gt fun h => hn (order_of_pole _ h)
  obtain ⟨c,hc⟩ := h.residue hv hi
  have hr : algebraMap k M c - x ≠ 0 := by
    intro hz
    exact hx ((sub_eq_zero.mp hz) ▸ isAlgebraic_algebraMap c)
  have ht' : 0 < fiberMult v x (algebraMap k M c) := by
    have hh := (order_pos v hr).mpr (by rw [v.map_sub_swap]; exact hc)
    unfold fiberMult
    omega
  have hy : fiberMult w (j x) (algebraMap F K (algebraMap k F c)) =
      fiberMult v x (algebraMap k M c) := by
    unfold fiberMult
    rw [← IsScalarTower.algebraMap_apply k F K,← j.commutes,← map_sub,he]
  rw [h.finite_term hv hd ht',hK.finite_term hw hD (hy.symm ▸ ht'),hy]

theorem CurveField.constants_genus :
    gapGenus F K = gapGenus k M := by
  apply le_antisymm (h.constants_gap_le hK gen ht)
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨D,hD⟩ := hK.derivation
  obtain ⟨x,hx,_⟩ := moving_transcendental hd
  obtain ⟨S,hs,_,he⟩ := h.ramification_support hd hx
  choose! p hp hp' using fun v hv => h.constant_place hK gen ht (v := v) hv
  have hinj : Set.InjOn p (S : Set (Valuation M ℤᵐ⁰)) := by
    intro v hv u hu he'
    apply Valuation.ext
    intro a
    by_cases hn : a = 0
    · simp [hn]
    apply order_equal_val hn hn
    rw [← hp' v (hs v hv) a,he',hp' u (hs u hu) a]
  have hi (w) (hw : w ∈ S.image p) : CurvePlace F w := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hp v (hs v hv)
  have hh := hK.ramification_le hD (ht x hx) hi
  rw [sum_image hinj] at hh
  have h₀ (v) (hv : v ∈ S) : ramificationTerm D (j x) (p v) = ramificationTerm d x v :=
    h.constant_term hK hd hD hx (hs v hv) (hp v (hs v hv)) (hp' v (hs v hv))
  rw [sum_congr rfl h₀,he,h.canonical_eq hd,hK.canonical_eq hD] at hh
  letI := finite_parameter h.fg h.trdeg hx
  have hl := parameter_change_le (x := x) gen
  omega

end Septic
