import Septic.TubeFactor

/-! Записка 38, §6. Группа на семи парах. -/
namespace Septic.Sheets
open Equiv Equiv.Perm Subgroup

/-- Перестановка, коммутирующая с чётными перестановками, тождественна.
Достаточно троек, не затрагивающих данную букву. -/
theorem centralizer_A7 {g : Perm Label} (h : ∀ a : A7, g * a.val = a.val * g) :
    g = 1 := by
  apply Equiv.ext
  intro i
  change g i = i
  by_contra hi
  have hc : 1 < (({i,g i} : Finset Label)ᶜ).card := by
    rw [Finset.card_compl,Finset.card_pair (Ne.symm hi),Fintype.card_fin]
    decide
  obtain ⟨j,l,hj,hl,hjl⟩ := Finset.one_lt_card_iff.mp hc
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hj hl
  let a : A7 := ⟨_,(isThreeCycle_swap_mul_swap_same (Ne.symm hj.2) (Ne.symm hl.2) hjl).mem_alternatingGroup⟩
  have he := Equiv.congr_fun (h a) i
  change g ((swap (g i) j * swap (g i) l) i) = (swap (g i) j * swap (g i) l) (g i) at he
  rw [mul_apply,swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hl.1),
    swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj.1),mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne hl.2 hjl.symm] at he
  exact hl.2 he.symm

/-- Любая подгруппа симметрической группы на семи буквах,
допускающая эпиморфизм на A₇, совпадает с A₇. -/
theorem image_eq_A7 (K : Subgroup (Perm Label)) (r : K →* A7)
    (hr : Function.Surjective r) : K = alternatingGroup Label := by
  letI := simple_A7
  have hk := Nat.card_le_card_of_surjective r hr
  rw [order_A7] at hk
  have hcard := K.index_mul_card
  rw [Nat.card_perm,Nat.card_fin,show Nat.factorial 7 = 5040 by decide] at hcard
  have hs : K.index ≤ 2 := by
    have := Nat.mul_le_mul_left K.index hk
    omega
  have ha := alternatingGroup_le_of_index_le_two hs
  let u := Subgroup.inclusion ha
  have hu : Function.Injective (r.comp u) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply (r.comp u).normal_ker.eq_bot_or_eq_top.resolve_right
    intro ht
    have hi : Function.Injective (fun a : A7 =>
        (⟨u a,show a ∈ (r.comp u).ker from ht.symm ▸ mem_top _⟩ :
          r.ker)) := by
      intro a b hab
      exact Subtype.ext (congrArg (fun x : r.ker => x.val.val) hab)
    have hle := Nat.card_le_card_of_injective _ hi
    have hp := r.ker.card_mul_index
    rw [index_ker,MonoidHom.range_eq_top.mpr hr,card_top,order_A7] at hp
    rw [order_A7] at hle
    have hh := Nat.card_le_card_of_injective K.subtype K.subtype_injective
    rw [Nat.card_perm,Nat.card_fin,show Nat.factorial 7 = 5040 by decide] at hh
    omega
  have hb : Function.Surjective (r.comp u) := Finite.injective_iff_surjective.mp hu
  have hz (x : K) (hx : r x = 1) : x = 1 := by
    apply Subtype.ext
    apply centralizer_A7
    intro a
    have hn : (alternatingGroup Label).Normal := inferInstance
    have hm := hn.conj_mem a.val a.property x.val
    let b : A7 := ⟨_,hm⟩
    have he : u b = x * u a * x⁻¹ := rfl
    have hba : b = a := by
      apply hu
      rw [MonoidHom.comp_apply,he,map_mul,map_mul,map_inv,hx,one_mul,inv_one,mul_one]
      rfl
    rw [hba,eq_mul_inv_iff_mul_eq] at he
    exact (congrArg Subtype.val he).symm
  refine le_antisymm ?_ ha
  intro g hg
  let x : K := ⟨g,hg⟩
  obtain ⟨a,he⟩ := hb (r x)
  have he' : u a = x := by
    apply mul_inv_eq_one.mp
    apply hz
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact he
  have he'' : a.val = g := congrArg Subtype.val he'
  exact he'' ▸ a.property

end Septic.Sheets
