import Septic.NinetyLayers
import Septic.TameConjugacy

/-! Записка 52. Минимальный размер орбиты, делимость на девяносто и критерий точного индекса. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable [IsAlgClosed k] [CharZero k] [CharZero M] {u : Label → k} (m : Model l s z)
open MulAction

include m

theorem Model.orbit_size (w : Place k M) :
    let n := Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) w)
    n = 360 ∨ n = 630 ∨ n = 1260 ∨ n = 2520 := by
  intro n
  haveI := m.properties.2.1
  haveI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  have hh := orbit_card k⟮s⟯ w
  rw [IsGalois.card_aut_eq_finrank,m.properties.2.2.1] at hh
  change n * _ = 2520 at hh
  rcases lt_or_ge 1 (w.val s) with hv | hv
  · rw [m.index_seven hv] at hh
    omega
  obtain ⟨a,ha⟩ := value_exists m.properties.1 hv
  by_cases h₀ : a = 0
  · subst a
    rw [m.index_four ha] at hh
    omega
  by_cases hb : a = branch l
  · subst a
    rw [m.index_two ha] at hh
    omega
  rw [m.index_one ha h₀ hb] at hh
  omega

theorem Model.orbit_bound (w : Place k M) :
    360 ≤ Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) w) ∧
      90 ∣ Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) w) := by
  have hh := m.orbit_size w
  dsimp only at hh
  omega

theorem Model.gcd_orbits (r : ℕ) :
    (∀ w : Place k M, r ∣ Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) w)) ↔ r ∣ 90 := by
  refine ⟨fun hr => ?_,fun hd w => dvd_trans hd (m.orbit_bound w).2⟩
  haveI := m.properties.2.1
  haveI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  obtain ⟨B⟩ := m.layers
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < B.four.card by rw [B.four_card]; decide)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.seven.card by rw [B.seven_card]; decide)
  let p : Place k M := ⟨v,((B.four_mem v).mp hv).1⟩
  let q : Place k M := ⟨u,((B.seven_mem u).mp hu).1⟩
  have hp := orbit_card k⟮s⟯ p
  have hq := orbit_card k⟮s⟯ q
  have ht : 1 < q.val s := lt_of_not_ge fun hh =>
    ((B.seven_mem u).mp hu).2.not_ge (order_nonneg _ hh)
  rw [m.index_four (w:=p) (finite_value B.four_mem hv),IsGalois.card_aut_eq_finrank,
    m.properties.2.2.1] at hp
  rw [m.index_seven ht,IsGalois.card_aut_eq_finrank,m.properties.2.2.1] at hq
  have hd := hr p
  have he := hr q
  rw [show Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) p) = 630 by omega] at hd
  rw [show Nat.card (orbit (M ≃ₐ[k⟮s⟯] M) q) = 360 by omega] at he
  exact (show Nat.gcd 630 360 = 90 by decide) ▸ Nat.dvd_gcd hd he

end Septic.Ninety
