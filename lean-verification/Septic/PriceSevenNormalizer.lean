import Septic.PriceSevenCycle

/-! Записка 58. §6. Нормализатор любой семёрки имеет порядок 42. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem prime_conjugate {G : Type*} [Group G] {P : Subgroup G} {r : ℕ} [Fact r.Prime]
    (hP : Nat.card P = r) {s t : P} (hs : s ≠ 1) (ht : t ≠ 1)
    {g : G} (hg : MulAut.conj g (s : G) = t) : g ∈ P.normalizer := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  change x ∈ P ↔ MulAut.conj g x ∈ P
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_prime_card (g':=⟨x,hx⟩) hP hs)
    have he : (s : G)^n = x := by
      simpa only [Subgroup.coe_zpow] using congrArg (fun z : P => (z : G)) hn
    rw [← he,map_zpow,hg]
    exact P.zpow_mem t.property _
  · intro hx
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_prime_card (g':=⟨MulAut.conj g x,hx⟩) hP ht)
    have he : (t : G)^n = MulAut.conj g x := by
      simpa only [Subgroup.coe_zpow] using congrArg (fun z : P => (z : G)) hn
    rw [← hg,← map_zpow] at he
    rw [← (MulAut.conj g).injective he]
    exact P.zpow_mem s.property _

theorem seven_normalizer (hP : Nat.card H = 7) : Nat.card H.normalizer = 42 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card' 7 (show 7 ∣ Nat.card H by rw [hP])
  have hs' : s ≠ 1 := by intro h;rw [h,orderOf_one] at hs;omega
  have hp := (Subgroup.orderOf_coe s).trans hs
  let T := {t : H // t ≠ 1}
  have ht : Nat.card T = 6 := by
    change Nat.card {t : H // ¬ t = 1} = 6
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun t : H => t = 1),
      Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,hP]
  let image (g : H.normalizer) : H :=
    ⟨MulAut.conj g.val (s : Perm Label),(Subgroup.mem_normalizer_iff.mp g.property _).mp s.property⟩
  have hn (g : H.normalizer) : image g ≠ 1 := by
    intro he
    have hu : MulAut.conj g.val (s : Perm Label) = 1 := congrArg Subtype.val he
    exact hs' (Subtype.ext ((MulAut.conj g.val).injective (hu.trans (map_one _).symm)))
  let f : H.normalizer → Label × T := fun g => (g.val 0,⟨image g,hn g⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro g k he
      exact Subtype.ext (conjugator_unique hp (congrArg Prod.fst he)
        (congrArg (fun y : Label × T => y.2.val.val) he))
    · rintro ⟨a,t⟩
      have ho : orderOf t.val.val = 7 := (Subgroup.orderOf_coe t.val).trans
        ((orderOf_eq_card_of_zpowers_eq_top (zpowers_eq_top_of_prime_card hP t.property)).trans hP)
      obtain ⟨g,hg,hc⟩ := conjugator_exists hp ho a
      exact ⟨⟨g,prime_conjugate hP hs' t.property hc⟩,
        Prod.ext hg (Subtype.ext (Subtype.ext hc))⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij),Nat.card_prod,Nat.card_fin,ht]

end Septic.Price
