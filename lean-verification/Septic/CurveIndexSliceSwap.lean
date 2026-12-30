import Septic.CurveIndexSliceFiber
import Septic.CurveIndexPencilSwap

/-! Записка 04. §4. Транспозиция над простым критическим значением на прямой u = 1. -/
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

theorem slice_swap [CharZero k] (hj : j = 1 ∨ j = 2) (ha : Critical j a)
    (he : sevenPolynomial u = slicePoly j (sliceValue j a)) {p : Perm Label}
    (hu : ∀ i, u (p i) = u i) (hp : p ≠ 1) : p.IsSwap := by
  have hs : p.support ⊆ univ.filter (fun i => u i = a) := by
    intro i hi
    have hh : 1 < (slicePoly j (sliceValue j a)).rootMultiplicity (u i) := by
      rw [← he,← fiber_card]
      exact one_lt_card.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,hu i⟩,
        i,mem_filter.mpr ⟨mem_univ _,rfl⟩,Perm.mem_support.mp hi⟩
    exact mem_filter.mpr ⟨mem_univ _,ha.unique hj hh⟩
  have hc := card_le_card hs
  rw [fiber_card,he,ha.doubled hj] at hc
  exact Perm.card_support_eq_two.mp (le_antisymm hc (Perm.two_le_card_support_of_ne_one hp))

variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois k⟮s⟯ M]

theorem slice_symmetric (hj : j = 1 ∨ j = 2)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = slicePoly j s) (hi : Function.Injective z)
    (hg : adjoin k⟮s⟯ (Set.range z) = ⊤) : Ninety.group k s z = ⊤ := by
  letI := finite_parameter h.fg h.trdeg ht
  obtain ⟨a,ha⟩ := critical_exists (M:=k) hj
  obtain ⟨w,hs⟩ := pencil_place h ht (sliceValue j a)
  obtain ⟨u,hu,he⟩ := slice_reduction h (j:=j) (by omega) hz hs
  obtain ⟨i,hi'⟩ := (slice_labels he a).mpr rfl
  have hl := slice_local (j:=j) (by omega) ht (slice_at hz i) (hu i) (sliceValue j a)
  rw [hi',ha.doubled hj,finite_index h ht hs] at hl
  obtain ⟨g,ho⟩ := generator (D:=k⟮s⟯) (w:=w) h
  obtain ⟨p,hp,hp'⟩ := slice_permute hz hi g.val
  have hn : p ≠ 1 := by
    rintro rfl
    have hh : g = 1 := Subtype.ext (label_ext hg hp')
    rw [hh,orderOf_one] at ho
    omega
  have hv (l) : u (p l) = u l := by
    have hh := same_value g (hu l)
    rw [hp'] at hh
    exact Ninety.unique (hu _) hh
  refine Perm.subgroup_eq_top_of_swap_mem (by decide) ?_ hp (slice_swap hj ha he hv hn)
  rw [← @Nat.card_eq_fintype_card (Ninety.group k s z)]
  exact Price.seven_dvd (slice_transitive (j:=j) (by omega) h ht hz hi)

end Septic.CurveIndex
