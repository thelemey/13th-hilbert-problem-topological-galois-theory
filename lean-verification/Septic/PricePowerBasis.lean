import Septic.PriceCurveSections

/-! Записка 58. §2. Степенные кратные базиса над полем функции с произвольным полюсом. -/
namespace Septic.Price
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
    {ι : Type} [Fintype ι] {u : ι → M}

theorem power_basis (hv : CurvePlace F v) (hx : placeOrder v x ≠ 0)
    (hu : LinearIndependent F⟮x⟯ u) (m : ℕ) :
    LinearIndependent F (fun a : ι × Fin (m+1) => x ^ a.2.val * u a.1) := by
  have hn : x ≠ 0 := by rintro rfl; simp [placeOrder] at hx
  have hi : LinearIndependent F (fun j : Fin (m+1) => x ^ j.val) := by
    refine independent_orders hv (fun _ => pow_ne_zero _ hn) ?_
    intro i j he
    have hh (k : ℕ) : placeOrder v (x^k) = (k:ℤ) * placeOrder v x := by
      simpa only [zpow_natCast] using order_zpow v x k
    simp only [hh] at he
    exact Fin.ext (Int.ofNat_inj.mp (mul_right_cancel₀ hx he))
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


theorem power_bound [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (ht : Transcendental F x) (m : ℕ) {V : Submodule F M} [FiniteDimensional F V]
    (hv : ∀ i j, j ≤ m → x^j * u i ∈ V) (hu : LinearIndependent F⟮x⟯ u) :
    m * Fintype.card ι ≤ finrank F V := by
  obtain ⟨S,hS,hx⟩ := h.support {x}
  have hh := h.positive hS (hx x (mem_singleton_self x)) ht
  have he : ∃ v ∈ S, placeOrder v x ≠ 0 := by
    by_contra! hn
    have hz : mapDegree S id x = 0 := sum_eq_zero fun w hw => by simp [poleOrder,hn w hw]
    exact hh.ne' hz
  obtain ⟨w,hw,h₀⟩ := he
  let f (a : ι × Fin (m+1)) : V := ⟨_,hv a.1 a.2.val (Nat.le_of_lt_succ a.2.isLt)⟩
  have hi : LinearIndependent F f :=
    LinearIndependent.of_comp V.subtype (power_basis (hS w hw) h₀ hu m)
  have hy := hi.fintype_card_le_finrank
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm] at hy
  exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans hy

end Septic.Price
