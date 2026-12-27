import Septic.GapDimension

/-! Записка 45. Полиномиальные кратные базиса поля функций над
F(x) дают независимое семейство с общим ограничением на полюса. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {n g : ℕ}

variable {ι : Type} [Fintype ι] {u : ι → M}

theorem parameter_monomials (hv : CurvePlace F v) (hx : placeOrder v x = -1)
    (hu : LinearIndependent F⟮x⟯ u) (m : ℕ) :
    LinearIndependent F (fun a : ι × Fin (m+1) => x ^ a.2.val * u a.1) := by
  have hn : x ≠ 0 := by rintro rfl; simp [placeOrder] at hx
  have hi : LinearIndependent F (fun j : Fin (m+1) => x ^ j.val) := by
    refine independent_orders hv (fun _ => pow_ne_zero _ hn) ?_
    intro i j he
    have hh (k : ℕ) : placeOrder v (x^k) = -(k:ℤ) := by
      simpa only [zpow_natCast,hx,mul_neg_one] using order_zpow v x k
    simp only [hh,neg_inj,Nat.cast_inj] at he
    exact Fin.ext he
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let z : F⟮x⟯ := AdjoinSimple.gen F x
  let r (i : ι) := ∑ j : Fin (m+1), c (i,j) • z ^ j.val
  have hr (i : ι) : (r i).val = ∑ j : Fin (m+1), c (i,j) • x ^ j.val := by
    change F⟮x⟯.val (r i) = _
    simp only [r,map_sum,map_smul,map_pow]
    rfl
  have he : ∑ i, r i • u i = 0 := by
    rw [Fintype.sum_prod_type] at hc
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
    change (r i).val * u i = _
    rw [hr,sum_mul]
    exact sum_congr rfl (fun j _ => smul_mul_assoc _ _ _)
  rintro ⟨i,j⟩
  have hh := Fintype.linearIndependent_iff.mp hu r he i
  exact Fintype.linearIndependent_iff.mp hi (fun j => c (i,j))
    ((hr i).symm.trans (congrArg Subtype.val hh)) j

theorem pole_product {a b : M} (w : Valuation M ℤᵐ⁰) :
    poleOrder w (a*b) ≤ poleOrder w a + poleOrder w b := by
  by_cases ha : a = 0
  · simp [ha,poleOrder,placeOrder]
  by_cases hb : b = 0
  · simp [hb,poleOrder,placeOrder]
  unfold poleOrder
  rw [order_mul w ha hb]
  omega

theorem pole_pow (w : Valuation M ℤᵐ⁰) (a : M) (m : ℕ) :
    poleOrder w (a^m) ≤ m * poleOrder w a := by
  induction m with
  | zero => simp [poleOrder,placeOrder]
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (pole_product w).trans (Nat.add_le_add_right ih _)

theorem parameter_poles (x : M) (u : ι → M) (m : ℕ) (w : Valuation M ℤᵐ⁰)
    (a : ι × Fin (m+1)) :
    poleOrder w (x ^ a.2.val * u a.1) ≤ m * poleOrder w x + ∑ i, poleOrder w (u i) :=
  (pole_product _).trans (Nat.add_le_add
    ((pole_pow _ _ _).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ a.2.isLt)))
    (single_le_sum (f := fun i => poleOrder w (u i)) (fun _ _ => Nat.zero_le _) (mem_univ _)))

end Septic
