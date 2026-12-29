import Septic.ThresholdOrbit

/-! Записка 53. Индекс ветвления равен порядку инерции, весь слой есть одна орбита. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]
    {T : Finset (Valuation M ℤᵐ⁰)}

omit [CharZero M] in
theorem full_fiber (h : CurveField k M) (hv : CurvePlace k v) (hw : AbovePlace v w.val)
    (ht : ∀ u, u ∈ T ↔ CurvePlace k u ∧ AbovePlace v u)
    (hs : ∑ u ∈ T, ramIndex v u = (finrank D M:ℤ)) :
    T = points D w ∧ ramIndex v w.val = (Nat.card (Ninety.inertia D w) : ℤ) := by
  let R := points D w
  have hh : R ⊆ T := by
    intro u hu
    obtain ⟨g,rfl⟩ := mem_points.mp hu
    exact (ht _).mpr ⟨(g • w).property,over_action g hw⟩
  have hn : 0 < (R.card:ℤ) := by
    have hh' : w.val ∈ R := mem_points.mpr ⟨1,rfl⟩
    exact_mod_cast card_pos.mpr ⟨_,hh'⟩
  have he : (∑ u ∈ R, ramIndex v u) = (R.card : ℤ) * ramIndex v w.val := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro u hu
    obtain ⟨g,rfl⟩ := mem_points.mp hu
    exact ram_action g w v
  have hp (u) (hu : u ∈ T) := ((ht u).mp hu).2.pos hv
  have hd : (finrank D M : ℤ) = R.card * (Nat.card (Ninety.inertia D w) : ℤ) := by
    rw [← IsGalois.card_aut_eq_finrank,← Ninety.orbit_card D w,Nat.cast_mul]
    exact congrArg (fun n : ℕ => (n:ℤ) * (Nat.card (Ninety.inertia D w) : ℤ))
      (points_card (D:=D) w).symm
  have hle : (∑ u ∈ R, ramIndex v u) ≤ ∑ u ∈ T, ramIndex v u :=
    sum_le_sum_of_subset_of_nonneg hh (fun u hu _ => (hp u hu).le)
  rw [he,hs,hd] at hle
  have hi := le_antisymm (le_of_mul_le_mul_left hle hn) (inertia_lower h hv hw)
  refine ⟨?_,hi⟩
  have hu := sum_sdiff hh (f:=ramIndex v)
  rw [he,hi,hs,hd] at hu
  refine le_antisymm (fun u h₁ => ?_) hh
  by_contra h₂
  have hpos : 0 < ∑ u ∈ T \ R, ramIndex v u :=
    sum_pos (fun u hu => hp u (mem_sdiff.mp hu).1) ⟨u,mem_sdiff.mpr ⟨h₁,h₂⟩⟩
  omega

theorem ram_order (h : CurveField k M) (hc : CurveField k D)
    (hv : CurvePlace k v) (hw : AbovePlace v w.val) :
    ramIndex v w.val = (Nat.card (Ninety.inertia D w) : ℤ) := by
  obtain ⟨T,ht,hs⟩ := hc.fiber_indices h hv
  exact (full_fiber h hv hw ht hs).2

end Septic.Threshold
