import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Записка 58. §§5, 8. Простота знакопеременной группы начиная с шести букв. -/
namespace Septic.Price
open Equiv Equiv.Perm Subgroup
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem commutator_mem {N : Subgroup (alternatingGroup α)} (hn : N.Normal)
    {g : alternatingGroup α} (hg : g ∈ N) (t : alternatingGroup α) : g*t*g⁻¹*t⁻¹ ∈ N := by
  simpa only [mul_assoc] using N.mul_mem hg (hn.conj_mem _ (N.inv_mem hg) t)

private theorem commutator_val (g t : alternatingGroup α) (a b c : α)
    (ht : t.val = swap a b * swap a c) :
    (g*t*g⁻¹*t⁻¹).val = swap (g.val a) (g.val b) * swap (g.val a) (g.val c) *
      (swap a c * swap a b) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, ht, mul_inv_rev, swap_inv]
  rw [← mul_assoc g.val, mul_swap_eq_swap_mul g.val a b, mul_assoc _ g.val,
    mul_swap_eq_swap_mul g.val a c, ← mul_assoc _ _ g.val, mul_inv_cancel_right]

private theorem two_fixed (h6 : 6 ≤ Fintype.card α) {N : Subgroup (alternatingGroup α)} (hn : N.Normal)
    {g : alternatingGroup α} (hg : g ∈ N) {a r s : α} (ha : g.val a ≠ a)
    (hr : g.val r = r) (hs : g.val s = s) (hrs : r ≠ s) : N = ⊤ := by
  have hra : r ≠ a := by rintro rfl; exact ha hr
  have has : a ≠ s := by rintro rfl; exact ha hs
  have hrga : r ≠ g.val a := by rw [← hr]; exact g.val.injective.ne hra
  let t : alternatingGroup α := ⟨_, (isThreeCycle_swap_mul_swap_same hra hrs has).mem_alternatingGroup⟩
  have ht := commutator_val g t r a s rfl
  rw [hr, hs, mul_assoc (swap r (g.val a)), swap_mul_self_mul] at ht
  have hc : IsThreeCycle (g*t*g⁻¹*t⁻¹).val :=
    ht.symm ▸ isThreeCycle_swap_mul_swap_same hrga hra ha
  rw [eq_top_iff, ← hc.alternating_normalClosure (by omega)]
  apply normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (commutator_mem hn hg t)

private theorem shrink {N : Subgroup (alternatingGroup α)} (hn : N.Normal) {g : alternatingGroup α} (hg : g ∈ N)
    {a c : α} (ha : g.val a ≠ a)
    (hc : c ≠ a ∧ c ≠ g.val a ∧ c ≠ g.val (g.val a)) :
    ∃ z ∈ N, z.val c ≠ c ∧ z.val.support ⊆ {a,g.val a,c,g.val (g.val a),g.val c} := by
  let b := g.val a
  have hab : a ≠ b := ha.symm
  let t : alternatingGroup α := ⟨_, (isThreeCycle_swap_mul_swap_same (Ne.symm hc.1) hab hc.2.1).mem_alternatingGroup⟩
  let z := g*t*g⁻¹*t⁻¹
  have hz : z.val = swap b (g.val c) * swap b (g.val b) *
      (swap a b * swap a c) := commutator_val g t a c b rfl
  have hzc : z.val c ≠ c := by
    rw [hz, mul_apply, mul_apply, mul_apply, swap_apply_right, swap_apply_left,
      swap_apply_left, swap_apply_of_ne_of_ne (g.val.injective.ne ha)
        (g.val.injective.ne (Ne.symm hc.2.1))]
    exact Ne.symm hc.2.2
  refine ⟨z,commutator_mem hn hg t,hzc,?_⟩
  intro i hi
  by_contra h
  apply mem_support.mp hi
  have hfix : z.val i = i := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rcases h with ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩
    rw [hz, mul_apply, mul_apply, mul_apply, swap_apply_of_ne_of_ne hi₁ hi₃,
      swap_apply_of_ne_of_ne hi₁ hi₂, swap_apply_of_ne_of_ne hi₂ hi₄,
      swap_apply_of_ne_of_ne hi₂ hi₅]
  exact hfix

theorem simple_six_up (h6 : 6 ≤ Fintype.card α) : IsSimpleGroup (alternatingGroup α) := by
  haveI : Nontrivial (alternatingGroup α) := alternatingGroup.nontrivial_of_three_le_card (by omega)
  constructor
  intro N hn
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  rw [eq_bot_iff_forall] at h
  push_neg at h
  obtain ⟨g, hg, hne⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : α, g.val a ≠ a := by
    by_contra! hfix
    exact hne (Subtype.ext (Equiv.ext hfix))
  let b := g.val a
  have hsmall : ({a,b,g.val b} : Finset α).card < Fintype.card α := by
    have h₁ := Finset.card_insert_le a ({b,g.val b} : Finset α)
    have h₂ := Finset.card_insert_le b ({g.val b} : Finset α)
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨c, hc⟩ : ∃ c : α, c ∉ ({a,b,g.val b} : Finset α) := by
    by_contra! hmem
    have hu := Finset.eq_univ_of_forall hmem
    rw [hu, Finset.card_univ] at hsmall
    exact (lt_irrefl _ hsmall)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let F : Finset α := {a,b,c,g.val b,g.val c}
  have hcard : 0 < Fᶜ.card := by
    have h₁ := Finset.card_insert_le a ({b,c,g.val b,g.val c} : Finset α)
    have h₂ := Finset.card_insert_le b ({c,g.val b,g.val c} : Finset α)
    have h₃ := Finset.card_insert_le c ({g.val b,g.val c} : Finset α)
    have h₄ := Finset.card_insert_le (g.val b) ({g.val c} : Finset α)
    rw [Finset.card_singleton] at h₄
    rw [Finset.card_compl]
    unfold F
    omega
  obtain ⟨z,hz,hzc,hsmall'⟩ := shrink hn hg ha hc
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hcard
  have hfix : z.val r = r := not_not.mp fun h => Finset.mem_compl.mp hr (hsmall' (mem_support.mpr h))
  have hr₁ : r ≠ c := by rintro rfl;exact hzc hfix
  have hr₂ : r ≠ z.val c := by rw [← hfix];exact z.val.injective.ne hr₁
  have hr₃ : r ≠ z.val (z.val c) := by rw [← hfix];exact z.val.injective.ne hr₂
  obtain ⟨y,hy,hyr,hs⟩ := shrink hn hz hzc ⟨hr₁,hr₂,hr₃⟩
  rw [hfix] at hs
  have hsize : y.val.support.card ≤ 4 := by
    refine le_trans (Finset.card_le_card hs) ?_
    have h₁ := Finset.card_insert_le c ({z.val c,r,z.val (z.val c),r} : Finset α)
    have h₂ := Finset.card_insert_le (z.val c) ({r,z.val (z.val c),r} : Finset α)
    have h₃ := Finset.card_insert_le (z.val (z.val c)) ({r} : Finset α)
    rw [Finset.card_singleton] at h₃
    rw [Finset.insert_eq_of_mem (by simp : r ∈ ({z.val (z.val c),r} : Finset α))] at h₁ h₂ ⊢
    omega
  have hyc : 1 < y.val.supportᶜ.card := by rw [Finset.card_compl];omega
  obtain ⟨u,v,hu,hv,huv⟩ := Finset.one_lt_card_iff.mp hyc
  simp only [Finset.mem_compl,mem_support,not_not] at hu hv
  exact two_fixed h6 hn hy hyr hu hv huv

end Septic.Price
