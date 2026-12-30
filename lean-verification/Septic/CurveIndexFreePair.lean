import Septic.CurveIndexFreeInvariant

/-! Записка 04. §7. Точная степень отношения сечений без общих нулей. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {H : Subgroup G} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
variable {ι : Type} {p : G →* Equiv.Perm ι} {x : ι → D}
variable {F₀ : Type} [Field F₀] [Algebra F₀ k] [Algebra F₀ D] [IsScalarTower F₀ k D] {b : D}

def AtBound (f : Valuation D ℤᵐ⁰ → ℤ) (w : Point k D) (a : D) : Prop :=
  w.val a = WithZero.exp (f w.val)

theorem at_bound : AtBound f w a ↔ a ≠ 0 ∧ placeOrder w.val a + f w.val = 0 := by
  constructor
  · intro h
    refine ⟨fun he => WithZero.exp_ne_zero (h.symm.trans (by rw [he,map_zero])),?_⟩
    rw [placeOrder,h,WithZero.log_exp,neg_add_cancel]
  rintro ⟨hx,h⟩
  rw [placeOrder] at h
  have he : f w.val = WithZero.log (w.val a) := by omega
  rw [AtBound,he,WithZero.exp_log (val_ne_zero _ hx)]

theorem pair_degree [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hd : Degree k f m) (hp : 0 < m)
    (ha : a ∈ divisorSpace k f) (hb : b ∈ divisorSpace k f) (h₀ : a ≠ 0)
    (he : ∀ w : Point k D, ¬ AtBound f w a → AtBound f w b) :
    Transcendental k (b/a) ∧ finrank k⟮b/a⟯ D = m := by
  obtain ⟨S,_,hh⟩ := zeros_degree h hd h₀ ha
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (hh.trans_ne hp.ne')
  have hf : ¬ AtBound f w a := fun hz => hw (by rw [zeros,(at_bound.mp hz).2];rfl)
  have h₁ := (at_bound.mp (he w hf)).1
  have heq (v : Point k D) : (poleOrder v.val (b/a) : ℤ) = placeOrder v.val a + f v.val := by
    have hu := (mem_series h₀).mp ha v
    have hv := (mem_series h₁).mp hb v
    have ht := he v
    rw [at_bound,at_bound] at ht
    rw [poleOrder,order_div _ h₁ h₀]
    omega
  have ht : Transcendental k (b/a) := by
    apply w.property.transcendental
    intro hz
    have hv := heq w
    rw [poleOrder,hz] at hv
    unfold zeros at hw
    omega
  obtain ⟨T,hT,hd'⟩ := hd
  obtain ⟨R,hR,hr⟩ := h.support {b/a,a}
  let U := T ∪ R
  have hu (v) (hv : v ∈ U) : CurvePlace k v :=
    (mem_union.mp hv).elim (hT.valid v) (hR v)
  have hc : Support k f U := ⟨hu,fun v hv => mem_union_left _ (hT.cover _ hv)⟩
  have hx (x) (hm : x ∈ ({b/a,a} : Finset D)) : Supported k U x :=
    fun v hv hn => mem_union_right _ (hr x hm v hv hn)
  have hs : ∑ v ∈ U, (poleOrder v (b/a) : ℤ) = ∑ v ∈ U, (placeOrder v a + f v) :=
    sum_congr rfl fun v hv => heq ⟨v,hu v hv⟩
  rw [sum_add_distrib,h.sum hu (hx a (by simp)),hc.sum hT,zero_add,hd',← Nat.cast_sum] at hs
  refine ⟨ht,?_⟩
  rw [← h.degree hu (hx (b/a) (by simp)) ht]
  exact Int.ofNat_inj.mp hs

end Septic.CurveIndex
