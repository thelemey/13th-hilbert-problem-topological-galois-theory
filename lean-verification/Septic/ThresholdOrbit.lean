import Septic.TameIndex
import Septic.RelativeHurwitz

/-! Записка 53. Действие на слое произвольной фактор-кривой. Оценка индекса без рационального параметра. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}

abbrev Aut (D : IntermediateField k M) := M ≃ₐ[D] M

theorem over_action (g : Aut D) (hw : AbovePlace v w.val) :
    AbovePlace v (g • w).val := by
  have he : (g • w).val.comap (algebraMap D M) = w.val.comap (algebraMap D M) := by
    ext x
    change w.val (g.symm (algebraMap D M x)) = w.val (algebraMap D M x)
    rw [g.symm.commutes]
  unfold AbovePlace
  rw [he]
  exact hw

theorem ram_action (g : Aut D) (w : Place k M) (v : Valuation D ℤᵐ⁰) :
    ramIndex v (g • w).val = ramIndex v w.val := by
  unfold ramIndex placeOrder
  rw [Ninety.action_value,g.symm.commutes]

theorem inertia_lower [IsAlgClosed k] [CharZero k] [Finite (Aut D)] (h : CurveField k M)
    (hv : CurvePlace k v) (hw : AbovePlace v w.val) :
    (Nat.card (Ninety.inertia D w) : ℤ) ≤ ramIndex v w.val := by
  have hn := hw.pos hv
  have he : algebraMap D M (localParameter v) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap D M).injective).mpr hv.parameter.1
  have hh := Ninety.inertia_dvd (D:=D) (w:=w) h he (localParameter v).property (n:=(ramIndex v w.val).toNat)
    (Int.toNat_of_nonneg hn.le).symm
  have hi := Nat.le_of_dvd (show 0 < (ramIndex v w.val).toNat by omega) hh
  omega

noncomputable def points (D : IntermediateField k M) [Finite (Aut D)] (w : Place k M) :
    Finset (Valuation M ℤᵐ⁰) :=
  letI : Finite (orbit (Aut D) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Aut D) w)
  univ.map ⟨fun p : orbit (Aut D) w => p.val.val,
    fun _ _ he => Subtype.ext (Subtype.ext he)⟩

theorem points_card [Finite (Aut D)] (w : Place k M) :
    (points D w).card = Nat.card (orbit (Aut D) w) := by
  letI : Finite (orbit (Aut D) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Aut D) w)
  simp [points,Nat.card_eq_fintype_card]

theorem mem_points [Finite (Aut D)] {u : Valuation M ℤᵐ⁰} :
    u ∈ points D w ↔ ∃ g : Aut D, (g • w).val = u := by
  letI : Finite (orbit (Aut D) w) := Finite.finite_mulAction_orbit w
  letI := Fintype.ofFinite (orbit (Aut D) w)
  unfold points
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_map.mp h
    obtain ⟨g,hg⟩ := p.property
    exact ⟨g,congrArg Subtype.val hg⟩
  rintro ⟨g,rfl⟩
  exact mem_map.mpr ⟨⟨g • w,mem_orbit _ _⟩,mem_univ _,rfl⟩

end Septic.Threshold
