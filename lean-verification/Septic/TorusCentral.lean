import Mathlib.GroupTheory.Sylow

/-! Записка 57. §4. Любое действие 2-группы на конечном множестве из двух и более точек допускает нетривиальную коммутирующую инволюцию. -/
namespace Septic.Torus
open Equiv
open scoped Classical
variable {G α : Type} [Group G] [Finite α]

theorem central_flip {H : Type} [Group H] [Finite H] [Nontrivial H] (hH : IsPGroup 2 H) :
    ∃ a : H, a ≠ 1 ∧ a*a = 1 ∧ ∀ g, g*a = a*g := by
  let Z := Subgroup.center H
  letI : Nontrivial Z := hH.center_nontrivial
  have hc : IsPGroup 2 Z := hH.to_subgroup Z
  obtain ⟨d,hd⟩ := hc.exists_card_eq
  have hn : d ≠ 0 := by
    intro he
    rw [he,pow_zero] at hd
    exact (Finite.one_lt_card (α:=Z)).ne hd.symm
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2
    (show 2 ∣ Nat.card Z by rw [hd];exact dvd_pow_self 2 hn)
  have he : z*z = 1 := by rw [← pow_two,← hz,pow_orderOf_eq_one]
  refine ⟨z.val,?_,congrArg Subtype.val he,(Subgroup.mem_center_iff.mp z.property)⟩
  intro h
  rw [show z = 1 from Subtype.ext h,orderOf_one] at hz
  contradiction

theorem central_permutation [Nontrivial α] (hG : IsPGroup 2 G) (π : G →* Perm α) :
    ∃ a : Perm α, a ≠ 1 ∧ (∀ i, a (a i) = i) ∧ ∀ g i, a (π g i) = π g (a i) := by
  rcases subsingleton_or_nontrivial π.range with h|h
  · obtain ⟨i,j,hij⟩ := exists_pair_ne α
    refine ⟨swap i j,?_,fun a => DFunLike.congr_fun (swap_swap i j) a,fun g a => ?_⟩
    · intro he
      have hh := DFunLike.congr_fun he i
      simp [hij.symm] at hh
    have hg : π g = 1 := congrArg Subtype.val (h.elim (π.rangeRestrict g) 1)
    rw [hg];rfl
  have hh : IsPGroup 2 π.range := hG.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  obtain ⟨a,hn,ha,hc⟩ := central_flip hh
  exact ⟨a.val,fun he => hn (Subtype.ext he),
    fun i => DFunLike.congr_fun (congrArg Subtype.val ha) i,
    fun g i => DFunLike.congr_fun (congrArg Subtype.val (hc (π.rangeRestrict g)).symm) i⟩

end Septic.Torus
