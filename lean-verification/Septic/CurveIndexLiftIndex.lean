import Septic.CurveIndexLiftCoset

/-! Записка 04. §2, лемма 3. Линеаризация на подгруппе убивает множитель её индексом. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {H : Subgroup G} {ρ : H →* (V ≃ₗ[k] V)}

theorem HasMultiplier.index_of_rep [Finite G] [Nontrivial V] (ha : HasMultiplier A c)
    (hr : ∀ a : H, Represents A a (ρ a)) : MultiplierKilled c H.index := by
  letI := Fintype.ofFinite (G ⧸ H)
  choose r he using ha.coset_ratio hr
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hh (g s : G) (i : G ⧸ H) : r g (s • i) * r s i = c g s * r (g*s) i := by
    have hu := ha g s (A i.out v)
    rw [he,map_smul,he,he,cosetStep_mul,map_mul,LinearEquiv.mul_apply,
      smul_smul,smul_smul,← mul_smul] at hu
    apply Units.ext
    have hn : A ((g*s) • i).out (ρ (cosetStep g (s • i)) (ρ (cosetStep s i) v)) ≠ 0 := by
      simpa only [ne_eq,LinearEquiv.map_eq_zero_iff] using hv
    apply smul_left_injective k hn
    rw [Units.val_mul,Units.val_mul,mul_comm (r g (s • i) : k)]
    exact hu
  rw [Subgroup.index,Nat.card_eq_fintype_card]
  refine ⟨fun g => ∏ i, r g i,fun g s => ?_⟩
  have he' : (∏ i, r g (s • i)) = ∏ i, r g i := Equiv.prod_comp (MulAction.toPerm s) (r g)
  dsimp only
  rw [← he',← prod_mul_distrib]
  simp only [hh,prod_mul_distrib,prod_const,card_univ]

end Septic.CurveIndex
