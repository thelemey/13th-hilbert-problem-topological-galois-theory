import Septic.LargeSymmetric
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! Записка 34, §3. Подгруппа A₇ малого индекса. -/
namespace Septic.CyclicTarget
open Equiv Subgroup

variable {A : Type} [Group A] {G : Subgroup A}

theorem order (e : A7 ≃* G) :
    Nat.card A = G.index * 2520 := by
  rw [← G.index_mul_card,← Nat.card_congr e.toEquiv,order_A7]

theorem small_index (e : A7 ≃* G) {t : ℕ} (ht : t ≤ 270)
    (hh : Nat.card A ≤ 84*(t-1)) : G.index ≤ 8 := by
  rw [order e] at hh
  omega

theorem trivial_core (e : A7 ≃* G) (hn : ¬ G.Normal) :
    G.normalCore = ⊥ := by
  letI := simple_A7
  letI := e.symm.isSimpleGroup
  have hh : (G.normalCore.subgroupOf G).Normal := inferInstance
  rcases hh.eq_bot_or_eq_top with h|h
  · exact (subgroupOf_eq_bot.mp h).eq_bot_of_le G.normalCore_le
  have he := le_antisymm G.normalCore_le (subgroupOf_eq_top.mp h)
  exact (hn (he ▸ (inferInstance : G.normalCore.Normal))).elim

variable [Finite A]

theorem nonnormal (e : A7 ≃* G) (hn : ¬ G.Normal) (hi : G.index ≤ 8) :
    G.index = 8 ∧ Nonempty (A ≃* alternatingGroup (Fin 8)) := by
  classical
  let X := A ⧸ G
  let φ := MulAction.toPermHom A X
  have hj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp
    (G.normalCore_eq_ker.symm.trans (trivial_core e hn))
  have hm := Nat.card_le_card_of_injective φ hj
  rw [order e,Nat.card_perm] at hm
  change G.index * 2520 ≤ G.index.factorial at hm
  have hpos : 0 < G.index := Nat.pos_of_ne_zero G.index_ne_zero_of_finite
  have h8 : G.index = 8 := by
    by_contra h
    have hu := hm.trans (Nat.factorial_le (show G.index ≤ 7 by omega))
    have h7 : Nat.factorial 7 = 5040 := by decide
    have hv := hm.trans (Nat.factorial_le (show G.index ≤ 2 by omega))
    have h2 : Nat.factorial 2 = 2 := by decide
    omega
  have hc : Nat.card X = 8 := h8
  letI := Fintype.ofFinite X
  have hf : Fintype.card X = 8 := (Nat.card_eq_fintype_card.symm).trans hc
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let R := φ.range
  let f : A ≃* R := MonoidHom.ofInjective hj
  have hr : Nat.card R = 20160 := by rw [← Nat.card_congr f.toEquiv,order e,h8]
  have hiR : R.index = 2 := by
    have hcR := R.index_mul_card
    rw [hr,Nat.card_perm,hc,show Nat.factorial 8 = 40320 by decide] at hcR
    omega
  have hl := Curve.large_subgroup R (by omega) (by rw [hiR,hf]; decide)
  have he : alternatingGroup X = R := eq_of_le_of_card_ge hl (by
    rw [hr,nat_card_alternatingGroup,hc]
    decide)
  let u := Fintype.equivFinOfCardEq hf
  exact ⟨h8,⟨(f.trans (MulEquiv.subgroupCongr he.symm)).trans u.altCongrHom⟩⟩

theorem normal_case (e : A7 ≃* G) [G.Normal]
    (hc : ∀ z : A, (∀ g : G, z * g.val = g.val * z) → z = 1)
    (aut : MulAut A7 ≃* Perm Label) :
    Nonempty (A ≃* A7) ∨ Nonempty (A ≃* Perm Label) := by
  let ψ : A →* MulAut G := MulAut.conjNormal
  have hj : Function.Injective ψ := by
    apply (injective_iff_map_eq_one ψ).mpr
    intro z hz
    apply hc z
    intro g
    have hg : z * g.val * z⁻¹ = g.val := congrArg Subtype.val
      (show ψ z g = g by rw [hz]; rfl)
    exact mul_inv_eq_iff_eq_mul.mp hg
  let u := (MulAut.congr e.symm).trans aut
  let f : A →* Perm Label := u.toMonoidHom.comp ψ
  have hf : Function.Injective f := u.injective.comp hj
  have h := Nat.card_le_card_of_injective f hf
  have hs : Nat.card (Perm Label) = 5040 := by rw [Nat.card_perm,Nat.card_fin]; decide
  rw [order e,hs] at h
  have hi : 0 < G.index := Nat.pos_of_ne_zero G.index_ne_zero_of_finite
  by_cases h1 : G.index = 1
  · left
    have ht := index_eq_one.mp h1
    have hb : Function.Bijective G.subtype :=
      ⟨Subtype.val_injective,fun a => ⟨⟨a,ht.symm ▸ mem_top a⟩,rfl⟩⟩
    exact ⟨(MulEquiv.ofBijective G.subtype hb).symm.trans e.symm⟩
  have h2 : G.index = 2 := by omega
  have he : Nat.card A = Nat.card (Perm Label) := by rw [hs,order e,h2]
  exact Or.inr ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,he⟩)⟩

theorem classification (e : A7 ≃* G) {t : ℕ} (ht : t ≤ 270)
    (hh : Nat.card A ≤ 84*(t-1))
    (hc : ∀ z : A, (∀ g : G, z * g.val = g.val * z) → z = 1)
    (aut : MulAut A7 ≃* Perm Label) :
    Nonempty (A ≃* A7) ∨ Nonempty (A ≃* Perm Label) ∨
      Nonempty (A ≃* alternatingGroup (Fin 8)) := by
  by_cases hn : G.Normal
  · exact (normal_case e hc aut).imp_right Or.inl
  exact Or.inr (Or.inr (nonnormal e hn (small_index e ht hh)).2)

end Septic.CyclicTarget
