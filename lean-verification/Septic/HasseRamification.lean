import Septic.HasseInfinity
import Septic.HasseBranching

/-! Записка 55. §2. Полная функция ветвления поля упорядоченных корней. Над бесконечностью все полюса параметра простые. -/
namespace Septic.HasseWitt
open Finset Polynomial IntermediateField Module Pic Frobenius
open scoped Classical WithZero IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : M}
    {z : Label → M} {w : Place k M} {a b : k} {u : Label → k}
    (h : CurveField k M) (ht : Transcendental k t)
    (hz : RootLabels t t (t^6) z)
variable [CharP k 17] [IsAlgClosed k] (m : Cover k t z)

open Ninety

include m

theorem Cover.infinite (hv : 1 < w.val t) :
    Nat.card (inertia k⟮t⟯ w) = 1 ∧ placeOrder w.val t = -1 ∧
      ∃ u : Label → k, (∀ i, Value w (z i/t) (u i)) ∧
        sevenPolynomial u = X^7+X ∧ Function.Injective u := by
  obtain ⟨u,hu,he⟩ := reduction_top m.roots m.properties.1 hv
  have hi := distinct_top he
  have hc : Nat.card (inertia k⟮t⟯ w) = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun g => ?_⟩
    obtain ⟨p,_,hp⟩ := permuting m.roots g.val
    refine Subtype.ext (label_ext m.gen fun i => ?_)
    have hl := same_value g (hu i)
    rw [map_div₀,hp,fixes] at hl
    rw [hp,hi (Ninety.unique (hu _) hl)]
    rfl
  haveI := m.properties.2.1
  haveI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  letI := charP_of_injective_algebraMap' k M 17
  have ht' : w.val t⁻¹ < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hv
  have hl := order_bound m.properties.1 (inverse_transcendental m.trans)
    (inverse_parameter k t) (w:=w) ht'
  rw [hc,inv_order] at hl
  have ho := order_of_pole _ hv
  exact ⟨hc,by omega,u,hu,he,hi⟩

theorem Cover.finite_index (hv : Value w t a) :
    placeOrder w.val (t-algebraMap k M a) = (Nat.card (inertia k⟮t⟯ w) : ℤ) ∧
    placeOrder w.val (t-algebraMap k M a) = 1 + ((disc (X:k[X])).rootMultiplicity a : ℤ) ∧
    placeOrder w.val (delta z) = ((disc (X:k[X])).rootMultiplicity a : ℤ) := by
  by_cases ha : (disc (X:k[X])).IsRoot a
  · obtain ⟨he,hc,ho⟩ := m.ramified hv ha
    have hm := (rootMultiplicity_pos (disc_separable k).ne_zero).mpr ha
    have hl := rootMultiplicity_le_one_of_separable (disc_separable k) a
    omega
  obtain ⟨u,hu,_⟩ := reduction m.roots m.properties.1 hv
  obtain ⟨_,he,hc,ho⟩ := m.ordinary hv hu ha
  rw [rootMultiplicity_eq_zero ha]
  omega

end Septic.HasseWitt
