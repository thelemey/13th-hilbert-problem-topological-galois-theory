import Septic.RootRigid
import Septic.RankTransport

/-! Записка 43, §7. Извлечение квадратных корней из общей
дроби даёт ранги три и один. Общий множитель произволен. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra M Ω]
    [Algebra k Ω] [IsScalarTower k M Ω] [CharZero k] [CharZero M] [CharZero Ω]
    [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic M Ω]
    {D : IntermediateField k M} {t : Label → M} {p q : M} {w : Label → Ω}

theorem root_rank_three (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (h : IndependentSquares (Sum.elim (fun i => t i-p) (fun i => t i-q)))
    (hw : ∀ i, w i ^ 2 = moving (algebraMap M Ω p) (algebraMap M Ω q)
      (algebraMap M Ω (t i))) : crossRank k w = 3 := by
  let j := algebraMap M Ω
  have hq' (i) : j (t i) - j q ≠ 0 := sub_ne_zero.mpr
    (j.injective.ne (sub_ne_zero.mp (second_pole hq (ht i))))
  have hl (i) : (w i * (j (t i)-j q))^2 = j ((t i-p)*(t i-q)) := by
    rw [moving_sqrt_linear (hw i) (hq' i),map_mul,map_sub,map_sub]
  have hs := signs_of_root h.paired hl
  have he : Algebra.trdeg k Ω = 3 := trdeg_algebraic_three hm
  have hv : Function.Injective w := by
    intro i l hel
    apply moving_injective (j.injective.comp hi)
      (sub_ne_zero.mpr (j.injective.ne (sub_ne_zero.mp (moving_distinct hq)))) hq'
    exact (hw i).symm.trans (by rw [hel,hw]; rfl)
  apply le_antisymm ((crossRank_le k w).trans he.le)
  by_contra! hh
  obtain ⟨d,hz,hk⟩ := exists_direction (crossField k w) (hh.trans_eq he.symm)
  have he' := velocity_of_normalized d hv (fun i => hk _ (subset_adjoin k _ (Set.mem_range_self i)))
  exact hz (root_rigid hd hm ht hi r hp hq hw hs d he')

theorem root_ranks (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q)
    (h : IndependentSquares (Sum.elim (fun i => t i-p) (fun i => t i-q)))
    {c : Ω} (hc : c ≠ 0)
    (hw : ∀ i, w i ^ 2 = c * moving (algebraMap M Ω p) (algebraMap M Ω q)
      (algebraMap M Ω (t i))) :
    crossRank k w = 3 ∧ crossRank k (fun i => w i ^ 2) = 1 := by
  constructor
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    have hn : s ≠ 0 := fun he => hc (by rw [← hs,he]; norm_num)
    rw [← crossRank_scale (inv_ne_zero hn) w]
    apply root_rank_three hd hm ht hi r hp hq h
    intro i
    rw [mul_pow,inv_pow,hs,hw,inv_mul_cancel_left₀ hc]
  · let j := IsScalarTower.toAlgHom k M Ω
    have he : (fun i => w i ^ 2) = fun i => c * (j ∘ (moving p q ∘ t)) i := by
      funext i
      rw [hw]
      simp only [Function.comp_apply,moving,map_div₀,map_sub]
      rfl
    rw [he,crossRank_scale hc,crossRank_map,
      moving_rank k (moving_distinct hq) (fun i => second_pole hq (ht i))]
    exact crossRank_curve r hi D hd ht

end Septic
