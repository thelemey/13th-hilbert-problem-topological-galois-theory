import Septic.HasseDistance
import Septic.HasseFinite

/-! Записка 55. §2. Простые слои, единственная пара с совпавшими вычетами и простой нуль разности на ветвлении. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)
variable [CharP k 17] [IsAlgClosed k] (m : Cover k t z)

open Equiv Ninety
include m

theorem Cover.ordinary (hv : Value w t a) (hu : ∀ i, Value w (z i) (u i))
    (ha : ¬(disc (X:k[X])).IsRoot a) :
    Function.Injective u ∧ placeOrder w.val (t-algebraMap k M a) = 1 ∧
      Nat.card (inertia k⟮t⟯ w) = 1 ∧ placeOrder w.val (delta z) = 0 := by
  have hh := order_identity m.trans m.roots hv
  rw [weight_sum m.roots,rootMultiplicity_eq_zero ha,Nat.cast_zero,zero_mul] at hh
  have hi : Function.Injective u := by
    intro i j he
    by_contra hn
    have hp := (order_pos _ (sub_ne_zero.mpr (m.roots.inj.ne hn))).mpr ((value_equal hu i j).mpr he)
    have hl := distance_delta m.roots hv hn
    omega
  have hc : Nat.card (inertia k⟮t⟯ w) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun g => ?_⟩
    obtain ⟨p,_,hp⟩ := permuting m.roots g.val
    refine Subtype.ext (label_ext m.gen fun i => ?_)
    have hl := same_value g (hu i)
    rw [hp] at hl
    rw [hp,hi (Ninety.unique (hu _) hl)]
    rfl
  obtain ⟨he,hl,_⟩ := m.index_le_two hv
  exact ⟨hi,by omega,hc,by omega⟩

theorem Cover.branching (hv : Value w t a) (hu : ∀ i, Value w (z i) (u i))
    (he : sevenPolynomial u = family a) (ha : (disc (X:k[X])).IsRoot a) :
    ∃ (i j : Label) (g : inertia k⟮t⟯ w), i ≠ j ∧
      (∀ r, g.val (z r) = z (swap i j r)) ∧ u i = u j ∧
      repeated a u = {i,j} ∧ placeOrder w.val (z i-z j) = 1 := by
  obtain ⟨_,hc,ho⟩ := m.ramified hv ha
  have hn : ∃ g : inertia k⟮t⟯ w, g ≠ 1 := by
    by_contra! hh
    have := Nat.card_eq_one_iff_exists.mpr (show ∃ x : inertia k⟮t⟯ w, ∀ y, y = x from ⟨1,hh⟩)
    omega
  obtain ⟨g,hg⟩ := hn
  obtain ⟨p,_,hp⟩ := permuting m.roots g.val
  obtain ⟨i,j,hij,rfl⟩ := m.inertia_swap hv g hg p hp
  have hs := (m.support_bound hv hu he g _ hp).1
  rw [Perm.support_swap hij] at hs
  have ht := same_value g (hu i)
  rw [hp,swap_apply_left] at ht
  have hq := Ninety.unique ht (hu j)
  have hc' : ({i,j} : Finset Label).card = 2 := by simp [hij]
  have hl := distance_delta m.roots hv hij
  have hd := (order_pos _ (sub_ne_zero.mpr (m.roots.inj.ne hij))).mpr ((value_equal hu i j).mpr hq)
  exact ⟨i,j,g,hij,hp,hq,(eq_of_subset_of_card_le hs ((m.repeated_bound hv hu).trans hc'.ge)).symm,
    by omega⟩

end Septic.HasseWitt
