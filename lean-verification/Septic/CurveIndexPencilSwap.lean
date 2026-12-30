import Septic.CurveIndexPencilFiniteIndex
import Septic.PriceSevenIndex

/-! Записка 04. §4. Транспозиция в инерции и полная симметрическая монодромия. -/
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

theorem critical_permutation [CharZero k] (hj : j = 1 ∨ j = 2)
    (he : sevenPolynomial u = pencil j (criticalParameter j k)) {p : Perm Label}
    (hu : ∀ i, u (p i) = u i) (hp : p ≠ 1) : p.IsSwap := by
  have hs : p.support ⊆ univ.filter (fun i => u i = criticalMark j k) := by
    intro i hi
    have hh : 1 < (pencil j (criticalParameter j k)).rootMultiplicity (u i) := by
      rw [← he,← fiber_card]
      exact one_lt_card.mpr ⟨p i,mem_filter.mpr ⟨mem_univ _,hu i⟩,
        i,mem_filter.mpr ⟨mem_univ _,rfl⟩,Perm.mem_support.mp hi⟩
    exact mem_filter.mpr ⟨mem_univ _,(pencil_only_double hj (critical_data hj k).1 hh).1⟩
  have hc := card_le_card hs
  rw [fiber_card,he,pencil_double hj] at hc
  exact Perm.card_support_eq_two.mp (le_antisymm hc (Perm.two_le_card_support_of_ne_one hp))

variable [IsAlgClosed k] [CharZero k] [CharZero M] [IsGalois k⟮s⟯ M]

theorem pencil_symmetric (hj : j = 1 ∨ j = 2)
    (h : CurveField k M) (ht : Transcendental k s)
    (hz : sevenPolynomial z = pencil j s) (hi : Function.Injective z)
    (hg : adjoin k⟮s⟯ (Set.range z) = ⊤) : Ninety.group k s z = ⊤ := by
  letI := finite_parameter h.fg h.trdeg ht
  obtain ⟨w,hs⟩ := pencil_place h ht (criticalParameter j k)
  obtain ⟨u,hu,he⟩ := pencil_reduction h (j:=j) (by omega) hz hs
  obtain ⟨g,ho⟩ := generator (D:=k⟮s⟯) (w:=w) h
  rw [pencil_finite_index hj h ht hz hi hg hs,if_neg (critical_data hj k).1,if_pos rfl] at ho
  obtain ⟨p,hp,hp'⟩ := pencil_permute hz hi g.val
  have hn : p ≠ 1 := by
    rintro rfl
    have hh : g = 1 := Subtype.ext (label_ext hg hp')
    rw [hh,orderOf_one] at ho
    contradiction
  have hv (i) : u (p i) = u i := by
    have hh := same_value g (hu i)
    rw [hp'] at hh
    exact Ninety.unique (hu _) hh
  refine Perm.subgroup_eq_top_of_swap_mem (by decide) ?_ hp (critical_permutation hj he hv hn)
  rw [← @Nat.card_eq_fintype_card (Ninety.group k s z)]
  exact Price.seven_dvd (pencil_transitive (j:=j) (by omega) (by omega) h ht hz hi)

end Septic.CurveIndex
