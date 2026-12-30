import Septic.PriceSevenCases
import Septic.PriceSevenList

/-! Записка 58. §4. Простота любой группы порядка 168 на семи буквах. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem plane_sevens (hc : Nat.card H = 168) : 48 ≤ Nat.card {g : H // orderOf g = 7} := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp (P : Sylow 7 H) : Nat.card (P : Subgroup H) = 7 := by
    have h7 : 7 ∣ Nat.card (P : Subgroup H) := P.dvd_card_of_dvd_card (by rw [hc];decide)
    have hd := (P : Subgroup H).card_subgroup_dvd_card
    obtain ⟨n,hn⟩ := P.isPGroup'.exists_card_eq
    rw [hn] at h7 ⊢
    rw [hn,hc] at hd
    by_cases h : 2 ≤ n
    · exact False.elim ((by decide : ¬7^2 ∣ 168) ((pow_dvd_pow 7 h).trans hd))
    have hh : n = 0 ∨ n = 1 := by omega
    rcases hh with rfl|rfl
    · exact False.elim ((by decide : ¬7 ∣ 7^0) h7)
    · exact pow_one _
  have hc' := sylow_seven_product (H:=H) (by rw [hc];decide)
  rw [hc] at hc'
  have he := many_prime_elements hp
  omega

theorem simple_plane (hc : Nat.card H = 168) : IsSimpleGroup H := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card,hc];decide)
  letI : IsPretransitive H Label := transitive_of_seven (by rw [hc];decide)
  letI : IsPreprimitive H Label := IsPreprimitive.of_prime_card (by rw [Nat.card_fin];decide)
  constructor
  intro N hn
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  have hf : fixedPoints N Label ≠ Set.univ := by
    intro ht
    apply hb
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    apply Subtype.ext
    apply Perm.ext
    intro x
    have hm : x ∈ fixedPoints N Label := by rw [ht];trivial
    exact hm (⟨g,hg⟩ : N)
  have ht : IsPretransitive N Label := IsQuasiPreprimitive.isPretransitive_of_normal hf
  let U := N.map H.subtype
  have hu : IsPretransitive U Label := by
    constructor
    intro x y
    obtain ⟨g,hg⟩ := exists_smul_eq N x y
    exact ⟨⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,hg⟩
  have ha : U ≤ A7 := by
    rintro _ ⟨g,_,rfl⟩
    exact order_168_even hc g.property
  have hl := seven_even_orders hu ha
  have hh : Nat.card U = Nat.card N := Subgroup.card_map_of_injective H.subtype_injective
  rw [hh] at hl
  have hd := N.index_mul_card
  have hd' : ¬7 ∣ N.index := by
    intro hi
    have he := Nat.mul_dvd_mul hi (show 7 ∣ Nat.card N from hh ▸ seven_dvd hu)
    rw [hd,hc] at he
    exact (by decide : ¬7*7 ∣ 168) he
  have hm (g : H) (hg : orderOf g = 7) : g ∈ N := by
    obtain ⟨x,hx⟩ := conjugate_in_subgroup N hg hd'
    have hh' := hn.conj_mem _ hx x⁻¹
    rw [inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at hh'
    exact hh'
  let f : {g : H // orderOf g = 7} → N := fun g => ⟨g.val,hm g.val g.property⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun g : N => g.val) he)
  have hw := (plane_sevens hc).trans (Nat.card_le_card_of_injective f hi)
  have hs := Nat.card_le_card_of_injective N.subtype N.subtype_injective
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  have he : Nat.card N = 168 := by omega
  rw [he,hc] at hd
  exact Subgroup.index_eq_one.mp (by omega)

theorem simple_plane_of_embedding {G : Type} [Group G] {σ : G →* Perm Label}
    (hi : Function.Injective σ) (hc : Nat.card G = 168) : IsSimpleGroup G := by
  let e := MonoidHom.ofInjective hi
  letI : IsSimpleGroup σ.range := simple_plane ((Nat.card_congr e.toEquiv).symm.trans hc)
  exact e.isSimpleGroup

end Septic.Price
