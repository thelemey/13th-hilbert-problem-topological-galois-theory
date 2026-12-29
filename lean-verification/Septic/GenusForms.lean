import Septic.GapDual
import Septic.FormDimension

/-! Записка 49, §7. Размерность пространства регулярных дифференциалов равна числу лакун. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

def regularSpace (d : Derivation F M M) : Submodule F M where
  carrier := {a | RegularForm d a}
  zero_mem' := fun v _ => by rw [map_zero]; exact zero_le'
  add_mem' ha hb v hv := v.map_add_le (ha v hv) (hb v hv)
  smul_mem' c _ ha v hv := by
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left zero_le' (hv.2 c)).trans (ha v hv)

variable [CharZero M] [IsAlgClosed F] (h : CurveField F M) (hd : d ≠ 0)
include h hd

theorem CurveField.gap_form_iff (hv : CurvePlace F v) :
    IsGap F v n ↔ ∃ a : M, a ≠ 0 ∧ RegularForm d a ∧
      placeOrder v a - placeOrder v (d (localParameter v)) = (n:ℤ)-1 :=
  ⟨h.form_of_gap hd hv,fun ⟨_,ha,hr,ho⟩ => hr.gap h hd hv ha ho⟩

theorem CurveField.full_forms :
    ∃ b : Fin (gapGenus F M) → M, (∀ i, RegularForm d (b i)) ∧ LinearIndependent F b := by
  obtain ⟨v,hv⟩ := h.has_place
  letI := (h.finite_gaps hv).fintype
  have he : Fintype.card {i | IsGap F v i} = gapGenus F M := by
    rw [h.genus_eq hv,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  let e := (Fintype.equivFinOfCardEq he).symm
  choose b hn hr ho using fun i => h.form_of_gap hd hv (e i).property
  refine ⟨b,hr,independent_orders hv hn ?_⟩
  intro i j hij
  apply e.injective
  apply Subtype.ext
  have hi := ho i
  have hj := ho j
  change placeOrder v (b i) = placeOrder v (b j) at hij
  omega

theorem CurveField.regular_dimension :
    FiniteDimensional F (regularSpace d) ∧ Module.finrank F (regularSpace d) = gapGenus F M := by
  obtain ⟨v,hv⟩ := h.has_place
  letI := (h.finite_gaps hv).fintype
  obtain ⟨L,hL⟩ := h.form_coordinates hd hv
  let f := L.comp (regularSpace d).subtype
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    exact Subtype.ext (hL _ a.property ha)
  letI := FiniteDimensional.of_injective f hf
  refine ⟨this,le_antisymm ?_ ?_⟩
  · have hh := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_pi] at hh
    rw [h.genus_eq hv,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact hh
  obtain ⟨b,hb,hi⟩ := h.full_forms hd
  let c (i) : regularSpace d := ⟨b i,hb i⟩
  have hc : LinearIndependent F c := LinearIndependent.of_comp (regularSpace d).subtype hi
  simpa only [Fintype.card_fin] using hc.fintype_card_le_finrank

omit hd in
theorem CurveField.normalized_forms :
    ∃ (d : Derivation F M M) (z : M), Transcendental F z ∧ d z = 1 ∧
      ∃ b : Fin (gapGenus F M) → M, (∀ i, RegularForm d (b i)) ∧ LinearIndependent F b := by
  obtain ⟨D,hD⟩ := h.derivation
  obtain ⟨z,hz,hn⟩ := moving_transcendental hD
  let d := (D z)⁻¹ • D
  have he : d z = 1 := by unfold d; rw [Derivation.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn]
  exact ⟨d,z,hz,he,h.full_forms (show d ≠ 0 by intro h0; rw [h0,Derivation.zero_apply] at he; exact zero_ne_one he)⟩

end Septic
