import Septic.CurveIndexArcCycleData

/-! Записка 04. §2, лемма 3. Постоянные остаточные корни в центре четверного слияния. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F] {β : F ≃ₐ[k] F} {a : Fin 3 → F}
    {b u v : F} {n : ℕ}

open Polynomial

theorem residual_fixed (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ a : Fin 3 → k, ResidualTriple 1 a := by
  let p := remPoly (1:k)
  have hs : p.Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).mpr
    intro z
    apply or_iff_not_imp_left.mpr
    intro hz
    have hr : remCubic 1 z = 0 := by
      simpa only [coe_aeval_eq_eval,rem_eval,p] using (not_not.mp hz)
    have hd := residual_simple hr
    rw [residual_slope] at hd
    rw [coe_aeval_eq_eval]
    unfold p remPoly
    rw [arcPolynomial_slope]
    exact hd
  have hc : Fintype.card (p.rootSet k) = 3 :=
    (card_rootSet_eq_natDegree hs (IsAlgClosed.splits_codomain _)).trans (rem_degree _)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,residual_of_distinct (Subtype.val_injective.comp e.injective) ?_⟩
  intro i
  have hh := (mem_rootSet.mp (e i).property).2
  simpa only [p,coe_aeval_eq_eval,rem_eval] using hh

theorem fixed_data [CharZero k] [IsAlgClosed k] (β : F ≃ₐ[k] F) :
    ∃ (a : Fin 3 → F) (b : F), ResidualTriple 1 a ∧ (∀ i, β (a i) = a i) ∧
      b^7 = -(∏ i, a i) ∧ b ≠ 0 ∧ β b = b := by
  obtain ⟨w,hw⟩ := residual_fixed k
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(∏ i, w i)) (by decide : 0 < 7)
  have hn : b ≠ 0 := by
    intro h
    rw [hw.product,h] at hb
    norm_num at hb
  refine ⟨algebraMap k F ∘ w,algebraMap k F b,
    residual_of_distinct ((algebraMap k F).injective.comp hw.inj) ?_,fun i => β.commutes _,
    ?_,(map_ne_zero_iff _ (algebraMap k F).injective).mpr hn,β.commutes _⟩
  · intro i
    simpa [remCubic,map_ofNat] using congrArg (algebraMap k F) (hw.root i)
  rw [← map_pow,hb,map_neg,map_prod]
  rfl

end Septic.CurveIndex
