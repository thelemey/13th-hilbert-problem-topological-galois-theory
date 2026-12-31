import Septic.CurveIndexMultiplierLine
import Mathlib.GroupTheory.Index

/-! Записка 04. §2, лемма 3. Произведение по смежным классам убивает множитель индексом циклической подгруппы. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}

theorem HasMultiplier.finite_lines {X : Type} [Fintype X] [MulAction G X]
    (ha : HasMultiplier A c) {w : X → V} (hn : ∀ i, w i ≠ 0)
    (he : ∀ g i, ∃ t : kˣ, A g (w i) = (t : k) • w (g • i)) :
    MultiplierKilled c (Fintype.card X) := by
  choose r hr using he
  have hh (g s : G) (i : X) : r g (s • i) * r s i = c g s * r (g*s) i := by
    have hu := ha g s (w i)
    rw [hr,map_smul,hr,hr,smul_smul,smul_smul,← mul_smul] at hu
    apply Units.ext
    apply smul_left_injective k (hn ((g*s) • i))
    rw [Units.val_mul,Units.val_mul,mul_comm (r g (s • i) : k)]
    exact hu
  refine ⟨fun g => ∏ i, r g i,fun g s => ?_⟩
  have he' : (∏ i, r g (s • i)) = ∏ i, r g i := Equiv.prod_comp (MulAction.toPerm s) (r g)
  dsimp only
  rw [← he',← prod_mul_distrib]
  simp only [hh,prod_mul_distrib,prod_const,card_univ]

theorem HasMultiplier.cyclic [Finite G] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ha : HasMultiplier A c) (h : G) :
    MultiplierKilled c (Subgroup.zpowers h).index := by
  obtain ⟨v,hv,t,ht⟩ := multiplier_line A h
  let X := G ⧸ Subgroup.zpowers h
  letI := Fintype.ofFinite X
  rw [Subgroup.index,Nat.card_eq_fintype_card]
  exact ha.finite_lines (w:=fun i : X => A i.out v) (fun _ => fun e => hv ((A _).map_eq_zero_iff.mp e))
    (ha.cosets ht)

end Septic.CurveIndex
