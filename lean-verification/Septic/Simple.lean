import Septic.Triples

/-! Записки 02, 03, 24 и 39. Простота A₇ без перечисления её элементов.
Первый коммутатор оставляет две метки неподвижными, второй даёт 3-цикл. -/

namespace Septic
open Equiv Equiv.Perm Subgroup

theorem order_A7 : Nat.card A7 = 2520 := by
  rw [A7, nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem commutator_mem {N : Subgroup A7} (hn : N.Normal)
    {g : A7} (hg : g ∈ N) (t : A7) : g*t*g⁻¹*t⁻¹ ∈ N := by
  simpa only [mul_assoc] using N.mul_mem hg (hn.conj_mem _ (N.inv_mem hg) t)

private theorem commutator_val (g t : A7) (a b c : Label)
    (ht : t.val = swap a b * swap a c) :
    (g*t*g⁻¹*t⁻¹).val = swap (g.val a) (g.val b) * swap (g.val a) (g.val c) *
      (swap a c * swap a b) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, ht, mul_inv_rev, swap_inv]
  rw [← mul_assoc g.val, mul_swap_eq_swap_mul g.val a b, mul_assoc _ g.val,
    mul_swap_eq_swap_mul g.val a c, ← mul_assoc _ _ g.val, mul_inv_cancel_right]

private theorem two_fixed {N : Subgroup A7} (hn : N.Normal)
    {g : A7} (hg : g ∈ N) {a r s : Label} (ha : g.val a ≠ a)
    (hr : g.val r = r) (hs : g.val s = s) (hrs : r ≠ s) : N = ⊤ := by
  have hra : r ≠ a := by rintro rfl; exact ha hr
  have has : a ≠ s := by rintro rfl; exact ha hs
  have hrga : r ≠ g.val a := by rw [← hr]; exact g.val.injective.ne hra
  let t : A7 := ⟨_, (isThreeCycle_swap_mul_swap_same hra hrs has).mem_alternatingGroup⟩
  have ht := commutator_val g t r a s rfl
  rw [hr, hs, mul_assoc (swap r (g.val a)), swap_mul_self_mul] at ht
  have hc : IsThreeCycle (g*t*g⁻¹*t⁻¹).val :=
    ht.symm ▸ isThreeCycle_swap_mul_swap_same hrga hra ha
  have hN : N.Normal := hn
  rw [eq_top_iff, ← hc.alternating_normalClosure (by decide)]
  apply normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (commutator_mem hn hg t)

theorem simple_A7 : IsSimpleGroup A7 := by
  constructor
  intro N hn
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  rw [eq_bot_iff_forall] at h
  push_neg at h
  obtain ⟨g, hg, hne⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : Label, g.val a ≠ a := by
    by_contra! hfix
    exact hne (Subtype.ext (Equiv.ext hfix))
  let b := g.val a
  have hab : a ≠ b := ha.symm
  have hsmall : ({a,b,g.val b} : Finset Label).card < Fintype.card Label := by
    have h₁ := Finset.card_insert_le a ({b,g.val b} : Finset Label)
    have h₂ := Finset.card_insert_le b ({g.val b} : Finset Label)
    rw [Finset.card_singleton] at h₂
    rw [Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ : ∃ c : Label, c ∉ ({a,b,g.val b} : Finset Label) := by
    by_contra! hmem
    have hu := Finset.eq_univ_of_forall hmem
    rw [hu, Finset.card_univ] at hsmall
    exact (lt_irrefl _ hsmall)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  let t : A7 := ⟨_, (isThreeCycle_swap_mul_swap_same (Ne.symm hc.1) hab hc.2.1).mem_alternatingGroup⟩
  let z := g*t*g⁻¹*t⁻¹
  have hz : z.val = swap b (g.val c) * swap b (g.val b) *
      (swap a b * swap a c) := commutator_val g t a c b rfl
  have hzc : z.val c ≠ c := by
    rw [hz, mul_apply, mul_apply, mul_apply, swap_apply_right, swap_apply_left,
      swap_apply_left, swap_apply_of_ne_of_ne (g.val.injective.ne ha)
        (g.val.injective.ne (Ne.symm hc.2.1))]
    exact Ne.symm hc.2.2
  let F : Finset Label := {a,b,c,g.val b,g.val c}
  have hcard : 1 < Fᶜ.card := by
    have h₁ := Finset.card_insert_le a ({b,c,g.val b,g.val c} : Finset Label)
    have h₂ := Finset.card_insert_le b ({c,g.val b,g.val c} : Finset Label)
    have h₃ := Finset.card_insert_le c ({g.val b,g.val c} : Finset Label)
    have h₄ := Finset.card_insert_le (g.val b) ({g.val c} : Finset Label)
    rw [Finset.card_singleton] at h₄
    rw [Finset.card_compl, Fintype.card_fin]
    unfold F
    omega
  have hfixed (i : Label) (hi : i ∈ Fᶜ) : z.val i = i := by
    simp only [F, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hi with ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩
    rw [hz, mul_apply, mul_apply, mul_apply, swap_apply_of_ne_of_ne hi₁ hi₃,
      swap_apply_of_ne_of_ne hi₁ hi₂, swap_apply_of_ne_of_ne hi₂ hi₄,
      swap_apply_of_ne_of_ne hi₂ hi₅]
  obtain ⟨r,s,hr,hs,hrs⟩ := Finset.one_lt_card_iff.mp hcard
  exact two_fixed hn (commutator_mem hn hg t) hzc (hfixed r hr) (hfixed s hs) hrs

/-- If the intersection of two normal subgroups kills a simple
noncommutative quotient, one of the two already kills it. -/
theorem one_kernel {H G : Type*} [Group H] [Group G] [IsSimpleGroup G]
    (nc : ∃ a b : G, a * b ≠ b * a)
    (f : H →* G) (hf : Function.Surjective f) {U V : Subgroup H}
    (hu : U.Normal) (hv : V.Normal) (h : U ⊓ V ≤ f.ker) :
    U ≤ f.ker ∨ V ≤ f.ker := by
  rcases (hu.map f hf).eq_bot_or_eq_top with u | u
  · exact Or.inl (U.map_eq_bot_iff.mp u)
  rcases (hv.map f hf).eq_bot_or_eq_top with v | v
  · exact Or.inr (V.map_eq_bot_iff.mp v)
  obtain ⟨a,b,hn⟩ := nc
  obtain ⟨x,hx,rfl⟩ : a ∈ U.map f := u.symm ▸ Subgroup.mem_top a
  obtain ⟨y,hy,rfl⟩ : b ∈ V.map f := v.symm ▸ Subgroup.mem_top b
  have hh : x*y*x⁻¹*y⁻¹ ∈ U ⊓ V := by
    constructor
    · simpa only [mul_assoc] using U.mul_mem hx (hu.conj_mem _ (U.inv_mem hx) y)
    · exact V.mul_mem (hv.conj_mem _ hy x) (V.inv_mem hy)
  have he := MonoidHom.mem_ker.mp (h hh)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
  exact False.elim (hn he)

/-- Записки 03 §6 и 24 §2. Применяется к ядрам над нормальным
замыканием, когда композиция полей содержит всё поле разложения. -/
theorem factor_one {H : Type*} [Group H] (f : H →* A7) (hf : Function.Surjective f)
    {ι : Type*} (N : ι → Subgroup H) (norm : ∀ i, (N i).Normal)
    (s : Finset ι) (h : (⨅ i ∈ s, N i) ≤ f.ker) : ∃ i ∈ s, N i ≤ f.ker := by
  classical
  have nc : ∃ a b : A7, a*b ≠ b*a := by
    by_contra! comm
    obtain ⟨x,hx⟩ := exists_ne (1 : A7)
    have hm : x ∈ Subgroup.center A7 := Subgroup.mem_center_iff.mpr (fun y => comm y x)
    rw [alternatingGroup.center_eq_bot (by simp [Label]), Subgroup.mem_bot] at hm
    exact hx hm
  letI := simple_A7
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    obtain ⟨x,hx⟩ := exists_ne (1 : A7)
    obtain ⟨z,rfl⟩ := hf x
    exact False.elim (hx (MonoidHom.mem_ker.mp (h.ge trivial)))
  | @insert a s _ ih =>
    rw [Finset.iInf_insert] at h
    have ns : (⨅ i ∈ s, N i).Normal :=
      Subgroup.normal_iInf_normal fun i => Subgroup.normal_iInf_normal fun _ => norm i
    rcases one_kernel nc f hf (norm a) ns h with ha | hs
    · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
    obtain ⟨i,hi,hk⟩ := ih hs
    exact ⟨i, Finset.mem_insert_of_mem hi, hk⟩

end Septic
