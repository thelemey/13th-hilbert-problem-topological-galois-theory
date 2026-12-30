import Septic.CurveIndexTurnCost
import Septic.CurveIndexCycleForms

/-! Записка 04. §6. Остатки для единственной оставшейся сигнатуры и тип тройки. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}
variable [IsAlgClosed k] [CharZero k] [CharZero D] [FiniteDimensional F D]

theorem three_cost (h : CurveField k D)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
    (hw : Nat.card (inertia F w) = 3) (ht : f w.val % 3 ≠ 0)
    (t : inertia F w) (ho : orderOf t = 3) :
    f w.val % 3 = 1 ∧ (π.symm t.val).val.cycleType = {3,3} := by
  have ha : orderOf (π.symm t.val) = 3 := by rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ho]
  let r := (f w.val % 3).toNat
  have hr : f w.val % (orderOf t:ℤ) = r := by rw [ho];unfold r;omega
  have hu : 1 ≤ r := by unfold r;omega
  rcases three_shapes ha with h₁|h₂
  · have hh := turn_cost h π hπ hf hd hc t hr (single_turns h₁)
    rw [hw] at hh
    omega
  have hh := turn_cost h π hπ hf hd hc t hr (double_turns h₂)
  rw [hw] at hh
  exact ⟨by unfold r at hh;omega,h₂⟩

theorem six_cost (h : CurveField k D)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
    (hw : Nat.card (inertia F w) = 6) : f w.val % 6 ≠ 5 := by
  obtain ⟨t,ht⟩ := generator (D:=F) (w:=w) h
  rw [hw] at ht
  have ha : orderOf (π.symm t.val) = 6 := by rw [MulEquiv.orderOf_eq,Subgroup.orderOf_coe,ht]
  have hb : (π.symm (t^2).val).val.cycleType = {3} := by
    rw [Subgroup.coe_pow,map_pow,Subgroup.coe_pow]
    exact six_square ha
  have he : orderOf (t^2) = 3 := by rw [orderOf_pow' _ (by decide : 2 ≠ 0),ht];decide
  intro hn
  have hr : f w.val % (orderOf (t^2):ℤ) = (↑(2:ℕ):ℤ) := by rw [he];omega
  have hh := turn_cost h π hπ hf hd hc (t^2) hr (single_turns hb)
  rw [hw] at hh
  omega

theorem last_residues [IsGalois F D] {u v : Point k D} (h : CurveField k D)
    (π : A7 ≃* Deck F) (hπ : ∀ g y, π g y = τ g y)
    (hf : Preserved τ f) (hd : Degree k f 84) (hc : SectionArray τ f c)
    (hg : gapGenus k D = 379)
    (hw : Nat.card (inertia F w) = 3) (hu : Nat.card (inertia F u) = 5)
    (hv : Nat.card (inertia F v) = 6) (t : inertia F w) (ho : orderOf t = 3) :
    f w.val % 3 = 1 ∧ f u.val % 5 = 1 ∧ f v.val % 6 = 3 ∧
      (π.symm t.val).val.cycleType = {3,3} := by
  have ha : Nat.card (Deck F) = 2520 := (Nat.card_congr π.symm.toEquiv).trans order_A7
  have hh := three_degree h π hπ hf hd ha hw hu hv (by decide) (by decide) (by rw [hg];decide)
  norm_num at hh
  have hr := row356 (a:=f w.val) (b:=f u.val) (c:=f v.val) hh
  have hs := six_cost h π hπ hf hd hc hv
  obtain ⟨h₁,h₂⟩ := three_cost h π hπ hf hd hc hw (by omega) t ho
  exact ⟨h₁,hr.1,by omega,h₂⟩

end Septic.CurveIndex
