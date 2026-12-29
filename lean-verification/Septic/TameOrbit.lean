import Septic.TamePlaces

/-! Записка 52. Оценка порядка нуля снизу для размера стабилизатора из полной степени дивизора. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

theorem orbit_card (D : IntermediateField k M) (w : Place k M) :
    Nat.card (orbit (M ≃ₐ[D] M) w) * Nat.card (inertia D w) = Nat.card (M ≃ₐ[D] M) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup (M ≃ₐ[D] M) w)

theorem orbit_sum [Finite (M ≃ₐ[D] M)] (hx : x ∈ D) (hw : w.val x < 1)
    {S : Finset (Valuation M ℤᵐ⁰)} (hS : ∀ v, v ∈ S ↔ CurvePlace k v ∧ v x < 1)
    (hn : x ≠ 0) :
    (Nat.card (orbit (M ≃ₐ[D] M) w) : ℤ) * placeOrder w.val x ≤ ∑ v ∈ S, placeOrder v x := by
  let G := M ≃ₐ[D] M
  let O := orbit G w
  haveI : Finite O := Finite.finite_mulAction_orbit w
  letI : Fintype O := Fintype.ofFinite _
  let f : O ↪ Valuation M ℤᵐ⁰ := ⟨fun q => q.val.val,
    fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  let T := univ.map f
  have hh (v) (hv : v ∈ T) : CurvePlace k v ∧ v x = w.val x := by
    obtain ⟨q,_,rfl⟩ := mem_map.mp hv
    refine ⟨q.val.property,?_⟩
    obtain ⟨g,hg⟩ := q.property
    change q.val.val x = w.val x
    rw [← hg,action_value,show g.symm x = x from g.symm.commutes (⟨x,hx⟩ : D)]
  have ht : T ⊆ S := by
    intro v hv
    exact (hS v).mpr ⟨(hh v hv).1,((hh v hv).2.trans_lt hw)⟩
  calc
    _ = ∑ _v ∈ T, placeOrder w.val x := by
      rw [sum_const,nsmul_eq_mul]
      change (Nat.card O : ℤ) * _ = _
      rw [Nat.card_eq_fintype_card,show T.card = Fintype.card O by simp [T]]
    _ = ∑ v ∈ T, placeOrder v x := sum_congr rfl fun v hv =>
      by rw [placeOrder,placeOrder,(hh v hv).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht fun v hv _ =>
      ((order_pos _ hn).mpr ((hS v).mp hv).2).le

theorem order_le_inertia [IsAlgClosed k] [CharZero M] [IsGalois D M] [FiniteDimensional D M]
    (hx : Transcendental k x) (he : k⟮x⟯ = D) (hw : w.val x < 1) :
    placeOrder w.val x ≤ (Nat.card (inertia D w) : ℤ) := by
  have hf : FiniteDimensional k⟮x⟯ M := by rw [he]; infer_instance
  obtain ⟨S,hS,hd⟩ := zero_divisor hx hf
  have hn : x ≠ 0 := fun hh => hx (hh.symm ▸ isAlgebraic_zero)
  have hm : x ∈ D := he ▸ mem_adjoin_simple_self k x
  have hh := orbit_sum hm hw hS hn
  rw [hd,he,← IsGalois.card_aut_eq_finrank,← orbit_card D w,Nat.cast_mul] at hh
  haveI : Finite (orbit (M ≃ₐ[D] M) w) := Finite.finite_mulAction_orbit w
  haveI : Nonempty (orbit (M ≃ₐ[D] M) w) := ⟨⟨w,mem_orbit_self _⟩⟩
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.card_pos)

end Septic.Ninety
