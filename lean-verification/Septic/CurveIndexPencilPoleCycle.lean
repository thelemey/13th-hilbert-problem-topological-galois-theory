import Septic.CurveIndexPencilPoleCount
import Septic.CurveIndexPencilFiniteCycle

/-! Записка 04. §§4, 7. Период метки обоих типов под действием инерции. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois k⟮s⟯ M]

theorem pole_cycle (hj : j = 1 ∨ j = 2)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (hs : 1 < w.val s) (i : Label) :
    CycleBound k⟮s⟯ w (z i) (if 1 < w.val (z i) then 7-j else j) := by
  obtain ⟨hl,hu⟩ := pencil_pole_count hj hz hs
  have hn := (pencil_at hz i).nonzero (by rintro rfl;simp at hs)
  split
  · next hx =>
      have ho := order_of_pole _ hx
      refine ⟨(z i)⁻¹,inv_ne_zero hn,by rw [inv_order];omega,?_,?_,?_⟩
      · rw [← infinite_index h ht hs,inv_order,mul_neg,(pencil_at hz i).pole hj hs hx]
      · intro σ hσ
        rwa [map_inv₀,inv_inj] at hσ
      refine ⟨(univ.filter fun l => 1 < w.val (z l)).image fun l => (z l)⁻¹,
        card_image_le.trans_eq hl,?_⟩
      intro g
      obtain ⟨p,_,hp⟩ := pencil_permute hz hi g.val
      refine mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [map_inv₀,hp]⟩
      rw [← hp,Ninety.invariant]
      exact hx
  next hx =>
    obtain ⟨_,ho,he⟩ := (pencil_at hz i).unit hj hs (le_of_not_gt hx)
    refine ⟨z i+1,(pencil_at hz i).shift (by omega),ho,?_,?_,?_⟩
    · rw [← infinite_index h ht hs,he]
    · intro σ hσ
      rwa [map_add,map_one,add_left_inj] at hσ
    refine ⟨(univ.filter fun l => w.val (z l) ≤ 1).image fun l => z l+1,
      card_image_le.trans_eq hu,?_⟩
    intro g
    obtain ⟨p,_,hp⟩ := pencil_permute hz hi g.val
    refine mem_image.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [map_add,hp,map_one]⟩
    rw [← hp,Ninety.invariant]
    exact le_of_not_gt hx

end Septic.CurveIndex
