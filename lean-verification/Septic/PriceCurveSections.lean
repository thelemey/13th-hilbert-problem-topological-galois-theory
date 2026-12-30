import Septic.PriceGrowth
import Septic.ParameterSpace

/-! Записка 58. §2. Пространства функций на данной кривой конечномерны. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}

abbrev Point (k D : Type) [Field k] [Field D] [Algebra k D] :=
  {v : Valuation D ℤᵐ⁰ // CurvePlace k v}

theorem point_bound (w : Point k D) (a : k) : w.val (algebraMap k D a) ≤ 1 :=
  w.property.2 a

noncomputable def cap (k : Type) [Field k] [Algebra k D] (A : Valuation D ℤᵐ⁰ → ℕ)
    (w : Point k D) : ℤᵐ⁰ := WithZero.exp (A w.val : ℤ)

noncomputable def space (k : Type) [Field k] [Algebra k D] (A : Valuation D ℤᵐ⁰ → ℕ) :=
  sections k (fun w : Point k D => w.val) point_bound (cap k A)

theorem mem_space : z ∈ space k A ↔ ∀ v, CurvePlace k v → poleOrder v z ≤ A v :=
  ⟨fun h w hw => pole_le_iff.mpr (h ⟨w,hw⟩),
    fun h w => pole_le_iff.mp (h w.val w.property)⟩

theorem finite_space [CharZero D] [IsAlgClosed k] (h : CurveField k D)
    (ha : ∀ w, CurvePlace k w → w ∉ S → A w = 0) :
    FiniteDimensional k (space k A) ∧ finrank k (space k A) ≤ (∑ w ∈ S, A w) + 1 := by
  obtain ⟨v,hv⟩ := h.has_place
  let T := insert v S
  have hd (w) (hw : CurvePlace k w) (hn : w ∉ T) : A w = 0 :=
    ha w hw (fun h => hn (mem_insert_of_mem h))
  have he : ∑ w ∈ T, A w = ∑ w ∈ S, A w := by
    by_cases hm : v ∈ S
    · simp [T,hm]
    simp [T,hm,ha v hv hm]
  obtain ⟨B,hB,L,hL⟩ := h.separate_poles (T:=∅) hv (mem_insert_self v S) (by simp) hd
  let f := L.comp (space k A).subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a hz
    exact Subtype.ext (hL a.val (mem_space.mp a.property) hz)
  letI : FiniteDimensional k (space k A) := FiniteDimensional.of_injective f hi
  refine ⟨inferInstance,?_⟩
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_option,Fintype.card_coe] at hl
  rw [he,card_empty] at hB
  omega

theorem exp_pole (v : Valuation D ℤᵐ⁰) (z : D) :
    WithZero.exp (poleOrder v z : ℤ) = max 1 (v z) := by
  by_cases h : v z ≤ 1
  · have hh := order_nonneg _ h
    have hz : poleOrder v z = 0 := by unfold poleOrder;omega
    rw [max_eq_left h,hz,Nat.cast_zero,WithZero.exp_zero]
  have hp := order_of_pole v (lt_of_not_ge h)
  rw [max_eq_right (lt_of_not_ge h).le,show (poleOrder v z : ℤ) = -placeOrder v z by
    unfold poleOrder;omega,placeOrder,neg_neg,WithZero.exp_log]
  exact ne_of_gt (lt_trans zero_lt_one (lt_of_not_ge h))

end Septic.Price
