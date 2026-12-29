import Septic.ThresholdSum

/-! Записка 53. Размер слоя и вклад одной орбиты, включая неразветвлённые слои. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
    {S : Finset (Valuation D ℤᵐ⁰)} {T : Valuation D ℤᵐ⁰ → Finset (Place k M)}

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsGalois D M] [FiniteDimensional D M]
    (h : CurveField k M) (r : Ramification D S T) (hv : v ∈ S)
include h r hv

theorem Ramification.indices : (∑ w ∈ T v, (Nat.card (Ninety.inertia D w) : ℤ)) = finrank D M := by
  have hc := base_curve (D:=D) h
  have hp := r.valid v hv
  obtain ⟨R,hr,hs⟩ := hc.fiber_indices h hp
  rw [← hs]
  refine sum_bij (fun w _ => w.val) (fun w hw => (hr _).mpr
    ⟨w.property,(r.fiber v hv w).mp hw⟩) (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro u hu
    obtain ⟨hu',ha⟩ := (hr u).mp hu
    exact ⟨⟨u,hu'⟩,(r.fiber v hv _).mpr ha,rfl⟩
  · intro w hw
    exact (ram_order h hc hp ((r.fiber v hv _).mp hw)).symm

theorem Ramification.weight :
    (∑ w ∈ T v, excess D w) = (finrank D M : ℤ) - (T v).card := by
  simp only [excess,sum_sub_distrib,r.indices h hv,sum_const,nsmul_eq_mul,mul_one]

theorem Ramification.size (hw : w ∈ T v) :
    (T v).card * Nat.card (Ninety.inertia D w) = finrank D M := by
  have hc := base_curve (D:=D) h
  have hp := r.valid v hv
  obtain ⟨R,hr,hs⟩ := hc.fiber_indices h hp
  have ha := (r.fiber v hv _).mp hw
  obtain ⟨he,hj⟩ := full_fiber h hp ha hr hs
  have he' : (T v).card = R.card := by
    refine card_bij (fun w _ => w.val) (fun w hw => (hr _).mpr
      ⟨w.property,(r.fiber v hv w).mp hw⟩) (fun _ _ _ _ he => Subtype.ext he) ?_
    intro u hu
    obtain ⟨hu',hb⟩ := (hr u).mp hu
    exact ⟨⟨u,hu'⟩,(r.fiber v hv _).mpr hb,rfl⟩
  rw [he',he,points_card,Ninety.orbit_card,IsGalois.card_aut_eq_finrank]

theorem Ramification.exists_order :
    ∃ e : ℕ, (T v).card * e = finrank D M ∧ ∀ w ∈ T v, Nat.card (Ninety.inertia D w) = e := by
  have ht : (T v).Nonempty := by
    by_contra hn
    have hh := r.indices h hv
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hh
    have hpos : 0 < finrank D M := finrank_pos
    omega
  obtain ⟨w,hw⟩ := ht
  exact ⟨_,r.size h hv hw,fun u hu => Nat.mul_left_cancel (card_pos.mpr ⟨w,hw⟩)
    ((r.size h hv hu).trans (r.size h hv hw).symm)⟩

end Septic.Threshold
