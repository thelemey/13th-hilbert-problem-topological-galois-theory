import Septic.CyclicOvergroup

/-! Записка 34, лемма 3. Все подгруппы индекса семь в A₇ —
стабилизаторы точек в стандартном действии. -/
namespace Septic.CyclicTarget
open Equiv MulAction
open scoped Classical

variable {H : Subgroup A7}

theorem split_card (s : Label → Prop)
    (hs : ∀ (g : H) (i : Label), s (g • i) ↔ s i) :
    Nat.card H ≤ (Fintype.card {i // s i}).factorial *
      (7 - Fintype.card {i // s i}).factorial := by
  let f (g : H) : Perm {i // s i} × Perm {i // ¬ s i} :=
    (g.val.val.subtypePerm (hs g),g.val.val.subtypePerm (fun i => not_congr (hs g i)))
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hsi : s i
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst he) ⟨i,hsi⟩)
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.snd he) ⟨i,hsi⟩)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,Nat.card_perm,Nat.card_perm,Nat.card_eq_fintype_card (α:={i // s i}),
    Nat.card_eq_fintype_card (α:={i // ¬s i}),Fintype.card_subtype_compl,
    Fintype.card_fin] at hc
  exact hc

theorem orbit_sizes (hc : Nat.card H = 360) (i : Label) :
    Fintype.card (orbit H i) = 1 ∨ Fintype.card (orbit H i) = 6 := by
  have he (g : H) (j : Label) : g • j ∈ orbit H i ↔ j ∈ orbit H i := by
    rw [← orbit_eq_iff,← orbit_eq_iff,orbit_smul]
  have h := split_card (· ∈ orbit H i) he
  rw [hc] at h
  have hd := (stabilizer H i).index_dvd_card
  rw [index_stabilizer,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,hc] at hd
  have hu : Fintype.card (orbit H i) ≤ 7 := Fintype.card_subtype_le _
  generalize Fintype.card (orbit H i) = n at *
  interval_cases n <;> first | decide | contradiction

theorem fixed_point (hc : Nat.card H = 360) : ∃ i : Label, ∀ g : H, g • i = i := by
  let s := orbit H (0 : Label)
  rcases orbit_sizes hc 0 with h|h
  · obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
    exact ⟨x.val,fun g => congrArg Subtype.val (hx (g • x))⟩
  have hc' : Fintype.card {i // i ∉ s} = 1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin]
    change 7 - Fintype.card (orbit H 0) = 1
    omega
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp hc'
  refine ⟨x.val,fun g => congrArg Subtype.val (hx ⟨g • x.val,?_⟩)⟩
  intro hm
  exact x.property (by simpa using mem_orbit_of_mem_orbit g⁻¹ hm)

theorem point_index (i : Label) : (stabilizer A7 i).index = 7 := by
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  letI : IsPretransitive A7 Label := is_one_pretransitive_iff.mp
    (isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _))
  rw [index_stabilizer_of_transitive,Nat.card_fin]

theorem point_card (hi : H.index = 7) : Nat.card H = 360 := by
  have h := H.index_mul_card
  rw [order_A7,hi] at h
  omega

theorem point_unique {i j : Label} (h : ∀ g : A7, g • i = i → g • j = j) : i = j := by
  by_contra hn
  obtain ⟨k,hk⟩ : ∃ k : Label, k ∉ ({i,j} : Finset Label) := by
    by_contra! hmem
    have hc := Finset.card_insert_le i ({j} : Finset Label)
    rw [Finset.eq_univ_of_forall hmem,Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at hc
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  letI : IsMultiplyPretransitive A7 Label (Nat.card Label - 2) :=
    AlternatingGroup.isMultiplyPretransitive Label
  have ht : IsMultiplyPretransitive A7 Label 2 :=
    isMultiplyPretransitive_of_le (n:=Nat.card Label - 2) (by simp [Label]) (Nat.sub_le _ _)
  obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp ht hn (Ne.symm hk.1)
  exact hk.2 (hg'.symm.trans (h g hg))

theorem index_seven (hi : H.index = 7) : ∃! i : Label, H = stabilizer A7 i := by
  obtain ⟨i,h⟩ := fixed_point (point_card hi)
  have he : H = stabilizer A7 i := Subgroup.eq_of_le_of_card_ge
    (fun g hg => mem_stabilizer_iff.mpr (h ⟨g,hg⟩)) (by
      rw [point_card hi,point_card (point_index i)])
  refine ⟨i,he,fun j hj => point_unique (fun g hg => ?_)⟩
  apply mem_stabilizer_iff.mp
  rw [← he,hj]
  exact mem_stabilizer_iff.mpr hg

end Septic.CyclicTarget
