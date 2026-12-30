import Septic.PriceCurveLower

/-! Записка 58. §2. Ограничения на полюса с предписанным конечным набором функций. -/
namespace Septic.Price
open Finset Module IntermediateField MvPolynomial
open scoped Classical WithZero IntermediateField
variable {k D : Type} [Field k] [Field D] [Algebra k D] {z : D} {v : Valuation D ℤᵐ⁰}
    {S : Finset (Valuation D ℤᵐ⁰)} {A B : Valuation D ℤᵐ⁰ → ℕ}
variable {J : Type} [Fintype J] {u : J → D}
variable [IsAlgClosed k] [CharZero D] (h : CurveField k D)

include h in
theorem curve_slope (u : J → D) (hs : ∀ w ∈ S, CurvePlace k w) (hz : Supported k S z) :
    ∃ (A : Valuation D ℤᵐ⁰ → ℕ) (C : ℕ), (∀ i, u i ∈ space k A) ∧
      ∀ t : ℕ, FiniteDimensional k (space k (plusPoles A z t)) ∧
        t * mapDegree S id z ≤ finrank k (space k (plusPoles A z t)) ∧
        finrank k (space k (plusPoles A z t)) ≤ t * mapDegree S id z + C := by
  obtain ⟨B,hB⟩ := curve_lower h hs hz
  let R := B ∪ univ.image u
  let A (w : Valuation D ℤᵐ⁰) := ∑ b ∈ R, poleOrder w b
  obtain ⟨T,hT,hc⟩ := h.support R
  have ha (b) (hb : b ∈ R) (w) : poleOrder w b ≤ A w :=
    single_le_sum (f:=fun a => poleOrder w a) (fun _ _ => Nat.zero_le _) hb
  refine ⟨A,(∑ w ∈ S ∪ T, A w) + 1,fun i => mem_space.mpr
    (fun w _ => ha _ (mem_union_right _ (mem_image_of_mem u (mem_univ i))) w),fun t => ?_⟩
  have hd (w) (hw : CurvePlace k w) (hn : w ∉ S ∪ T) : plusPoles A z t w = 0 := by
    have hm : placeOrder w z = 0 := not_ne_iff.mp
      (fun hh => hn (mem_union_left _ (hz w hw hh)))
    have hh (a) (ha : a ∈ R) : placeOrder w a = 0 := not_ne_iff.mp
      (fun he => hn (mem_union_right _ (hc a ha w hw he)))
    have hy : A w = 0 := sum_eq_zero fun a ha => by simp [poleOrder,hh _ ha]
    simp [plusPoles,hy,poleOrder,hm]
  obtain ⟨hf,hu⟩ := finite_space h hd
  refine ⟨hf,hB t _ hf ?_,hu.trans_eq ?_⟩
  · intro a ha' j hj
    apply mem_space.mpr
    intro w _
    rw [plusPoles,add_comm]
    exact (pole_product _).trans (Nat.add_le_add
      ((pole_pow w z j).trans (Nat.mul_le_mul_right _ hj)) (ha _ (mem_union_left _ ha') w))
  have he : ∑ w ∈ S ∪ T, poleOrder w z = mapDegree S id z := by
    apply Eq.symm
    change (∑ w ∈ S, poleOrder w z) = ∑ w ∈ S ∪ T, poleOrder w z
    apply sum_subset subset_union_left
    intro w hw hn
    by_cases hw' : CurvePlace k w
    · have h₀ : placeOrder w z = 0 := not_ne_iff.mp (fun h₀ => hn (hz w hw' h₀))
      simp [poleOrder,h₀]
    exact False.elim (hw' (hT w
      ((mem_union.mp hw).resolve_left hn)))
  simp only [plusPoles,sum_add_distrib,← mul_sum,he]
  omega

end Septic.Price
