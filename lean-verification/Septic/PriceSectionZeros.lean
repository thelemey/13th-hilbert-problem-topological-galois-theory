import Septic.PriceDivisorSpace
import Septic.PriceShortSpectrum

/-! Записка 58. §3. Эффективный дивизор нулей сечения и его полная степень. -/
namespace Septic.Price
open Finset Module
open scoped Classical WithZero
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {f : Valuation D ℤᵐ⁰ → ℤ} {m n : ℕ} {a z : D}

noncomputable def zeros (f : Valuation D ℤᵐ⁰ → ℤ) (z : D) (w : Point k D) : ℕ :=
  (placeOrder w.val z + f w.val).toNat

theorem zeros_degree [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) :
    ∃ T : Finset (Point k D), (∀ w, 0 < zeros f z w → w ∈ T) ∧ ∑ w ∈ T, zeros f z w = m := by
  obtain ⟨S,hS,he⟩ := hd
  obtain ⟨R,hR,hr⟩ := h.support {z}
  let U := S ∪ R
  have hu (w) (hw : w ∈ U) : CurvePlace k w :=
    (mem_union.mp hw).elim (hS.valid w) (hR w)
  have hc : Pic.Support k f U := ⟨hu,fun w hw => mem_union_left _ (hS.cover _ hw)⟩
  have ht : Supported k U z :=
    fun w hw hn => mem_union_right _ (hr z (mem_singleton_self _) w hw hn)
  let i : U ↪ Point k D := ⟨fun w => ⟨w.val,hu _ w.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun w : Point k D => w.val) he)⟩
  refine ⟨U.attach.map i,?_,?_⟩
  · intro w hw
    have hm : w.val ∈ U := by
      by_contra hn
      have h₀ := not_ne_iff.mp (mt (ht w.val w.property) hn)
      have h₁ := not_ne_iff.mp (mt (hc.cover w.val) hn)
      simp [zeros,h₀,h₁] at hw
    exact mem_map.mpr ⟨⟨w.val,hm⟩,mem_attach _ _,rfl⟩
  apply Int.ofNat_inj.mp
  rw [sum_map,Nat.cast_sum]
  have hx (w : U) : (zeros f z (i w) : ℤ) = placeOrder w.val z + f w.val :=
    Int.toNat_of_nonneg ((mem_series hz).mp hs (i w))
  simp only [hx]
  rw [sum_attach U (fun w => placeOrder w z + f w),sum_add_distrib,h.sum hu ht,
    hc.sum hS,he,zero_add]

open MulAction
variable {H : Type} [Group H] [MulAction H (Point k D)]

theorem realizes [CharZero D] [IsAlgClosed k] (h : CurveField k D) (hd : Degree k f m)
    (hz : z ≠ 0) (hs : z ∈ divisorSpace k f) (hi : ∀ g : H, ∀ w : Point k D, f (g • w).val = f w.val)
    (ho : ∀ g : H, ∀ w : Point k D, (g • w).val z = w.val z) :
    Realized H (Point k D) m := by
  obtain ⟨T,ht,he⟩ := zeros_degree h hd hz hs
  exact ⟨zeros f z,T,fun g w => by rw [zeros,zeros,hi,placeOrder,ho,placeOrder],ht,he⟩

theorem base_point_free [Finite H] [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (hd : Degree k f m) {W : Submodule k D} (hle : W ≤ divisorSpace k f) (hn : W ≠ ⊥)
    (hor : ∀ w : Point k D, m < Nat.card (orbit H w))
    (hst : ∀ w : Point k D, (∀ a ∈ W, a ≠ 0 → 0 < zeros f a w) →
      ∀ g : H, ∀ a ∈ W, a ≠ 0 → 0 < zeros f a (g • w)) (w : Point k D) :
    ∃ a ∈ W, a ≠ 0 ∧ zeros f a w = 0 := by
  obtain ⟨a,ha,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨T,ht,he⟩ := zeros_degree h hd h₀ (hle ha)
  by_contra! hh
  have hv (g : H) : 0 < zeros f a (g • w) :=
    hst w (fun z hz h => Nat.pos_of_ne_zero (hh z hz h)) g a ha h₀
  exact (hor w).not_ge ((full_orbit_le (zeros f a) (fun g => ht _ (hv g)) hv).trans_eq he)

end Septic.Price
