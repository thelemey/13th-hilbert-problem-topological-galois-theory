import Septic.HassePermuting
import Septic.HasseCollision
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Записка 55. §2. Получение транспозиции из единственного двойного корня на слое t = −6. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)

open Equiv Ninety

theorem moved_multiple {g : Perm Label} (he : sevenPolynomial u = family a)
    (hu : ∀ i, u (g i) = u i) {i : Label} (hi : g i ≠ i) :
    1 < (family a).rootMultiplicity (u i) := by
  rw [← he,← fiber_card]
  exact one_lt_card.mpr ⟨g i,mem_filter.mpr ⟨mem_univ _,hu i⟩,
    i,mem_filter.mpr ⟨mem_univ _,rfl⟩,hi⟩

theorem swap_of_moving [CharP k 17] {g : Perm Label} (he : sevenPolynomial u = family (-6:k))
    (hu : ∀ i, u (g i) = u i) (hg : g ≠ 1) : g.IsSwap := by
  have hs : g.support ⊆ univ.filter (fun i => u i = -2) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,unique_double (moved_multiple he hu (Perm.mem_support.mp hi))⟩
  have hc := card_le_card hs
  rw [fiber_card,he,double_root] at hc
  exact Perm.card_support_eq_two.mp (le_antisymm hc (Perm.two_le_card_support_of_ne_one hg))

variable [IsAlgClosed k] [CharP k 17] [CharP M 17] [IsGalois k⟮t⟯ M]
    (hg : adjoin k⟮t⟯ (Set.range z) = ⊤)
include h ht hz hg

theorem has_swap : ∃ g ∈ group k t z, g.IsSwap := by
  obtain ⟨w,hv⟩ := place_exists h ht (-6)
  obtain ⟨u,hu,he⟩ := reduction hz h hv
  obtain ⟨σ,hσ⟩ := nontrivial_inertia h ht hz hv
  obtain ⟨g,hm,hg'⟩ := permuting hz σ.val
  refine ⟨g,hm,swap_of_moving he (fun i => ?_) ?_⟩
  · have hh := same_value σ (hu i)
    rw [hg'] at hh
    exact Ninety.unique (hu _) hh
  · rintro rfl
    exact hσ (Subtype.ext (label_ext hg hg'))

theorem full : group k t z = ⊤ := by
  obtain ⟨g,hm,hs⟩ := has_swap h ht hz hg
  refine Perm.subgroup_eq_top_of_swap_mem (by decide) ?_ hm hs
  rw [← @Nat.card_eq_fintype_card (group k t z)]
  exact seven_dvd _ (transitive ht hz)

end Septic.HasseWitt
