import Septic.HasseRepeated

/-! Записка 55. §2. Знак точно различает элементы инерции в конечном слое. Индекс ветвления не превосходит двух. -/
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

theorem Cover.inertia_swap (hv : Value w t a) (g : inertia k⟮t⟯ w) (hg : g ≠ 1)
    (p : Perm Label) (hp : ∀ i, g.val (z i) = z (p i)) : p.IsSwap := by
  obtain ⟨u,hu,he⟩ := reduction m.roots m.properties.1 hv
  have hn : p ≠ 1 := by rintro rfl;exact hg (Subtype.ext (label_ext m.gen hp))
  exact Perm.card_support_eq_two.mp (le_antisymm (m.support_bound hv hu he g p hp).2
    (Perm.two_le_card_support_of_ne_one hn))

theorem Cover.inertia_bound (hv : Value w t a) : Nat.card (inertia k⟮t⟯ w) ≤ 2 := by
  obtain ⟨ρ,hρ⟩ := m.galois
  let ψ := ρ.symm.toMonoidHom.comp (inertia k⟮t⟯ w).subtype
  let χ := Perm.sign.comp ψ
  have hi : Function.Injective χ := by
    apply (injective_iff_map_eq_one χ).mpr
    intro g hg
    by_contra hn
    have hp (i : Label) : g.val (z i) = z (ψ g i) := by
      change g.val (z i) = z (ρ.symm g.val i)
      rw [← hρ,ρ.apply_symm_apply]
    have hs : χ g = -1 := (m.inertia_swap hv g hn (ψ g) hp).sign_eq
    rw [hg] at hs
    exact (by decide : (1:ℤˣ) ≠ -1) hs
  have hc := Nat.card_le_card_of_injective χ hi
  rwa [@Nat.card_eq_fintype_card ℤˣ,Fintype.card_units_int] at hc

theorem Cover.index_le_two (hv : Value w t a) :
    0 < placeOrder w.val (t-algebraMap k M a) ∧
    placeOrder w.val (t-algebraMap k M a) ≤ (Nat.card (inertia k⟮t⟯ w) : ℤ) ∧
    Nat.card (inertia k⟮t⟯ w) ≤ 2 := by
  letI := charP_of_injective_algebraMap' k M 17
  haveI := m.properties.2.1
  exact ⟨(order_pos _ (shift_ne m.trans a)).mpr (value_iff.mp hv),
    finite_bound m.properties.1 m.trans hv,m.inertia_bound hv⟩

theorem Cover.ramified (hv : Value w t a) (ha : (disc (X:k[X])).IsRoot a) :
    placeOrder w.val (t-algebraMap k M a) = 2 ∧
    Nat.card (inertia k⟮t⟯ w) = 2 ∧ placeOrder w.val (delta z) = 1 := by
  obtain ⟨he,hc,hi⟩ := m.index_le_two hv
  have hm := (rootMultiplicity_pos (disc_separable k).ne_zero).mpr ha
  have hm' := rootMultiplicity_le_one_of_separable (disc_separable k) a
  have hh := order_identity m.trans m.roots hv
  rw [weight_sum m.roots,show (disc (X:k[X])).rootMultiplicity a = 1 by omega,
    Nat.cast_one,one_mul] at hh
  omega

end Septic.HasseWitt
