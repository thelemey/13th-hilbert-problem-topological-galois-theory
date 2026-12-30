import Septic.CyclicMargins
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Записка 34, §4. Подсчёт сопряжений в циклическую подгруппу. -/
namespace Septic.CyclicTarget
open Finset Subgroup
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

theorem cyclic_count (Z : Subgroup G) [IsCyclic Z] (d : ℕ) :
    Nat.card {z : Z // orderOf z = d} ≤ Nat.totient d := by
  by_cases hd : d ∣ Fintype.card Z
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype,IsCyclic.card_orderOf_eq_totient hd]
  have hi : IsEmpty {z : Z // orderOf z = d} :=
    ⟨fun z => hd (z.property ▸ (orderOf_dvd_card (x:=z.val)))⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
  exact Nat.zero_le _

noncomputable def hits (Z : Subgroup G) (x : G) : ℕ :=
  Nat.card {a : G // MulAut.conj a x ∈ Z}

theorem hits_le (Z : Subgroup G) [IsCyclic Z] (x : G) :
    hits Z x ≤ Nat.totient (orderOf x) * Nat.card (centralizer ({x} : Set G)) := by
  let T := {a : G // MulAut.conj a x ∈ Z}
  let U := {z : Z // orderOf z = orderOf x}
  let p (a : T) : U :=
    ⟨⟨MulAut.conj a.val x,a.property⟩,by
      rw [← Subgroup.orderOf_coe]
      exact (MulAut.conj a.val).orderOf_eq x⟩
  have rep (u : U) : ∃ b : G, ∀ a : T, p a = u → MulAut.conj b x = MulAut.conj a.val x := by
    by_cases h : ∃ a : T, p a = u
    · obtain ⟨a,rfl⟩ := h
      exact ⟨a.val,fun c hc => congrArg (fun y : U => y.val.val) hc.symm⟩
    exact ⟨1,fun a ha => (h ⟨a,ha⟩).elim⟩
  choose b hb using rep
  have hc (a : T) : (b (p a))⁻¹ * a.val ∈ centralizer ({x} : Set G) := by
    apply mem_centralizer_singleton_iff.mpr
    rw [← mul_inv_eq_iff_eq_mul,← MulAut.conj_apply,map_mul,MulAut.mul_apply,
      ← hb (p a) a rfl,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  let f (a : T) : U × centralizer ({x} : Set G) :=
    (p a,⟨(b (p a))⁻¹ * a.val,hc a⟩)
  have hi : Function.Injective f := by
    intro a c h
    have hu : p a = p c := congrArg Prod.fst h
    have he : (b (p a))⁻¹ * a.val = (b (p c))⁻¹ * c.val :=
      congrArg (fun y => y.2.val) h
    rw [hu] at he
    exact Subtype.ext (mul_left_cancel he)
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (cyclic_count Z _))

theorem sum_orders {B : Bounds} (I : Subgroup G) [IsCyclic I] (w : I → ℕ)
    (hw : ∀ i : I, i ≠ 1 → w i ≤ B.cap (orderOf i)) :
    ∑ i ∈ (univ.erase (1 : I)), w i ≤
      ((List.range (Fintype.card I + 1)).map (term B (Fintype.card I))).sum := by
  let e := Fintype.card I
  have he : 0 < e := Fintype.card_pos
  have hm (i : I) (_ : i ∈ univ.erase 1) : orderOf i ∈ range (e+1) :=
    mem_range.mpr (Nat.lt_succ.mpr (Nat.le_of_dvd he (orderOf_dvd_card (x:=i))))
  have heq (n : ℕ) : ((List.range n).map (term B e)).sum =
      ∑ i ∈ range n, term B e i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  rw [← sum_fiberwise_of_maps_to hm,heq]
  apply sum_le_sum
  intro d _
  let S := (univ.erase (1 : I)).filter (fun i => orderOf i = d)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    have hd : d ∣ e := hx'' ▸ (orderOf_dvd_card (x:=x))
    have hd' : 2 ≤ d := by
      have hh := orderOf_pos x
      have hn := mt orderOf_eq_one_iff.mp (mem_erase.mp hx').1
      omega
    have hc : S.card ≤ Nat.totient d := by
      rw [← IsCyclic.card_orderOf_eq_totient (α:=I) hd]
      exact card_le_card (filter_subset_filter _ (erase_subset _ _))
    rw [term,if_pos ⟨hd',hd⟩]
    refine le_trans (sum_le_sum (g:=fun _ => B.cap d) ?_) ?_
    · intro i hi
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      exact hw i (mem_erase.mp hi').1
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  change (∑ i ∈ S, w i) ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact Nat.zero_le _

end Septic.CyclicTarget
