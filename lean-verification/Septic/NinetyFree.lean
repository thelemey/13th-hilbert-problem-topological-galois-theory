import Septic.NinetySections
import Septic.NinetyOrbits

/-! Записка 52. Свобода от базисных точек уже для системы, натянутой на орбиту одного ненулевого сечения. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)
open MulAction
variable (B : Layers l s)

include m B

theorem Model.orbit_free (hx : x ≠ 0) (hs : x ∈ B.sections) (w : Place k M) :
    ∃ g : M ≃ₐ[k⟮s⟯] M, placeOrder w.val (g x) + B.coeff w.val = 0 := by
  let G := M ≃ₐ[k⟮s⟯] M
  let O := orbit G w
  haveI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  haveI : Finite O := Finite.finite_mulAction_orbit w
  letI : Fintype O := Fintype.ofFinite _
  obtain ⟨S,hS,hc,he⟩ := B.degree_section m.properties.1 x
  let F (v : Valuation M ℤᵐ⁰) := placeOrder v x + B.coeff v
  have hn := (B.section_iff hx).mp hs
  have hh : ∃ q : O, F q.val.val = 0 := by
    by_contra! h
    let j : O ↪ Valuation M ℤᵐ⁰ := ⟨fun q => q.val.val,
      fun _ _ he => Subtype.ext (Subtype.ext he)⟩
    let T := univ.map j
    have hu (v) (hv : v ∈ T) : v ∈ S ∧ 1 ≤ F v := by
      obtain ⟨q,_,rfl⟩ := mem_map.mp hv
      have hh : 0 ≤ F (j q) := hn q.val
      have hh' : F (j q) ≠ 0 := h q
      exact ⟨hc q.val (h q),by omega⟩
    have ht : T ⊆ S := fun v hv => (hu v hv).1
    have hl : (T.card : ℤ) ≤ 90 := calc
      _ = ∑ _v ∈ T, (1:ℤ) := by simp
      _ ≤ ∑ v ∈ T, F v := sum_le_sum fun v hv => (hu v hv).2
      _ ≤ ∑ v ∈ S, F v := sum_le_sum_of_subset_of_nonneg ht fun v hv _ => hn ⟨v,hS v hv⟩
      _ = 90 := he
    have h₀ : 360 ≤ Nat.card O := (m.orbit_bound w).1
    rw [Nat.card_eq_fintype_card] at h₀
    rw [show T.card = Fintype.card O by simp [T]] at hl
    omega
  obtain ⟨q,hq⟩ := hh
  obtain ⟨g,hg⟩ := q.property
  refine ⟨g.symm,?_⟩
  unfold F at hq
  rw [← hg,B.invariant_coeff,placeOrder,action_value] at hq
  exact hq

theorem Model.free (hx : x ≠ 0) (hs : x ∈ B.sections) (w : Place k M) :
    ∃ y ∈ B.sections, y ≠ 0 ∧ placeOrder w.val y + B.coeff w.val = 0 := by
  obtain ⟨g,hg⟩ := m.orbit_free B hx hs w
  exact ⟨g x,B.translate g hs,(_root_.map_ne_zero g).mpr hx,hg⟩

end Septic.Ninety
