import Septic.NinetyCurve
import Septic.TamePeriod

/-! Записка 52. Вычисление индекса по числу возможных образов каждой метки под действием инерции. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
open MulAction
variable {D : IntermediateField k M} {π : M}

def CycleBound (D : IntermediateField k M) (w : Place k M) (y : M) (n : ℕ) : Prop :=
  ∃ x : M, x ≠ 0 ∧ 0 < placeOrder w.val x ∧
    (Nat.card (inertia D w) : ℤ) = n * placeOrder w.val x ∧
    (∀ σ : M ≃ₐ[D] M, σ x = x → σ y = y) ∧
    ∃ S : Finset M, S.card ≤ n ∧ ∀ g : inertia D w, g.val x ∈ S

variable {n r : ℕ}

theorem CycleBound.divides (hc : CycleBound D w y n) : n ∣ Nat.card (inertia D w) := by
  obtain ⟨x,_,hp,he,_⟩ := hc
  refine ⟨(placeOrder w.val x).toNat,?_⟩
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_mul,Int.toNat_of_nonneg hp.le,he]

theorem CycleBound.fixes [IsAlgClosed k] [CharZero k] [Finite (inertia D w)]
    (hc : CycleBound D w y n) (h : CurveField k M) (g : inertia D w)
    (hg : orderOf g = Nat.card (inertia D w)) (hd : n ∣ r) : (g.val^r) y = y := by
  obtain ⟨x,hn,hp,he,hf,S,hs,hm⟩ := hc
  rw [← hg] at he
  have hh := hf _ (period h g hn hp he S hs fun i => by rw [← Subgroup.coe_pow]; exact hm _)
  obtain ⟨t,rfl⟩ := hd
  rw [pow_mul]
  induction t with
  | zero => rw [pow_zero]; rfl
  | succ t ih =>
    rw [pow_succ]
    change ((g.val^n)^t) ((g.val^n) y) = _
    rw [hh,ih]

theorem Model.index_by_cycles [CharZero k] [IsAlgClosed k] [CharZero M]
    (m : Model l s z) (n : Label → ℕ)
    (hc : ∀ i, CycleBound k⟮s⟯ w (z i) (n i))
    (hm : ∀ i, n i ∣ r) (ha : ∃ i, n i = r) : Nat.card (inertia k⟮s⟯ w) = r := by
  have h := m.properties.1
  haveI := finite_parameter h.fg h.trdeg m.trans
  obtain ⟨g,hg⟩ := generator (D:=k⟮s⟯) (w:=w) h
  have he : g.val^r = 1 := label_ext (generated m.gen) fun i => (hc i).fixes h g hg (hm i)
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [Subgroup.orderOf_coe,hg] at hd
  obtain ⟨i,hi⟩ := ha
  exact Nat.dvd_antisymm hd (hi ▸ (hc i).divides)

end Septic.Ninety
