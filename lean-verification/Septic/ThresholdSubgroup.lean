import Septic.ThresholdSum
import Septic.DiagonalField

/-! Записка 53. Гурвиц для подгруппы в исходных обозначениях инерции. -/
namespace Septic.Threshold
open Finset IntermediateField Module Pic MulAction
open scoped Classical IntermediateField WithZero Septic.Ninety
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {v : Valuation D ℤᵐ⁰} {w : Place k M}
variable {G : Type} [Group G] (π : G ≃* Aut D)

def localGroup (w : Place k M) : Subgroup G :=
  (Ninety.inertia D w).comap π.toMonoidHom

noncomputable def localEquiv (w : Place k M) : localGroup π w ≃* Ninety.inertia D w where
  toFun g := ⟨π g.val,g.property⟩
  invFun g := ⟨π.symm g.val,by
    change π (π.symm g.val) ∈ Ninety.inertia D w
    rw [π.apply_symm_apply]
    exact g.property⟩
  left_inv g := Subtype.ext (π.symm_apply_apply _)
  right_inv g := Subtype.ext (π.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (π.map_mul _ _)

variable [FiniteDimensional D M] (H : Subgroup G)

noncomputable abbrev subbase :=
  (fixedField (H.map π.toMonoidHom)).restrictScalars k

theorem sub_count (w : Place k M) :
    Nat.card ↥(localGroup π w ⊓ H) ≤ Nat.card (Ninety.inertia (subbase π H) w) := by
  let J := H.map π.toMonoidHom
  let e := subgroupEquivAlgEquiv J
  let f : ↥(localGroup π w ⊓ H) → J :=
    fun g => ⟨π g.val,⟨g.val,g.property.2,rfl⟩⟩
  let F : ↥(localGroup π w ⊓ H) → Ninety.inertia (subbase π H) w :=
    fun g => ⟨e (f g),g.property.1⟩
  letI : FiniteDimensional (subbase π H) M := inferInstanceAs (FiniteDimensional (fixedField J) M)
  apply Nat.card_le_card_of_injective F
  intro g r he
  have he' : e (f g) = e (f r) := congrArg Subtype.val he
  exact Subtype.ext (π.injective (congrArg Subtype.val (e.injective he')))

theorem sub_bound [CharZero k] [CharZero M] [IsAlgClosed k]
    (h : CurveField k M) (U : Finset (Place k M)) :
    (∑ w ∈ U, ((Nat.card ↥(localGroup π w ⊓ H) : ℤ) - 1)) ≤
      2 * (gapGenus k M:ℤ) - 2 + 2 * Nat.card H := by
  let J := H.map π.toMonoidHom
  let R := subbase π H
  letI : FiniteDimensional R M := inferInstanceAs (FiniteDimensional (fixedField J) M)
  letI : IsGalois R M := galois_fixed J
  have he : finrank R M = Nat.card H :=
    (finrank_fixedField_eq_card J).trans (Subgroup.card_map_of_injective π.injective)
  obtain ⟨_,_,r⟩ := ramification (D:=R) h (base_curve h)
  rw [← he]
  refine le_trans (sum_le_sum (fun w _ => ?_)) (r.sum_le U)
  exact sub_le_sub (Int.ofNat_le.mpr (sub_count π H w)) le_rfl

end Septic.Threshold
