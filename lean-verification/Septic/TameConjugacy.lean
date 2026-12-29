import Septic.TameIndex

/-! Записка 52. Транзитивность на местах с одинаковым значением параметра. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

theorem full_orbit [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois D M]
    (h : CurveField k M) (hx' : Transcendental k x) (he : k⟮x⟯ = D)
    (hw : w.val x < 1) (q : Place k M) (hq : q.val x < 1) :
    q ∈ orbit (M ≃ₐ[D] M) w := by
  have hf := finite_parameter h.fg h.trdeg hx'
  obtain ⟨S,hS,hd⟩ := zero_divisor hx' hf
  haveI : FiniteDimensional D M := by rw [← he]; exact hf
  have hx : x ∈ D := he ▸ mem_adjoin_simple_self k x
  have hn : x ≠ 0 := fun hh => hx' (hh.symm ▸ isAlgebraic_zero)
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
  have hm : q.val ∈ T := by
    by_contra ht'
    have hh' := sum_lt_sum_of_subset ht ((hS q.val).mpr ⟨q.property,hq⟩) ht'
      ((order_pos _ hn).mpr hq) (fun v hv _ => ((order_pos _ hn).mpr ((hS v).mp hv).2).le)
    have hu (v) (hv : v ∈ T) : placeOrder v x = placeOrder w.val x := by
      rw [placeOrder,placeOrder,(hh v hv).2]
    rw [sum_congr rfl hu,sum_const,nsmul_eq_mul,hd,he,index h hx' he hw,
      ← IsGalois.card_aut_eq_finrank,← orbit_card D w,Nat.cast_mul] at hh'
    have hc : T.card = Nat.card (orbit (M ≃ₐ[D] M) w) := by
      change T.card = Nat.card O
      simp only [T,card_map,card_univ,Nat.card_eq_fintype_card]
    rw [hc] at hh'
    exact lt_irrefl _ hh'
  obtain ⟨p,_,hp⟩ := mem_map.mp hm
  exact (show p.val = q from Subtype.ext hp) ▸ p.property

end Septic.Ninety
