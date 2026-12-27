import Septic.LogOverlap

/-! Записка 48, §§1–4. Линейный критерий в поле одного корня.
Если U одномерно, существование выбора ранга один равносильно
проверке h²/z на любом ненулевом элементе U. -/
namespace Septic
open Module
variable {k E A : Type} [Field k] [Field E] [Field A]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [CharZero E] [Algebra.IsAlgebraic E A]
variable {M : Type} [Field M] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra.IsAlgebraic E M] (σ : Label ↪ (A →ₐ[E] M))
variable [CharZero M] [FiniteDimensional E A] (hd : finrank E A = 7)
    {z h : A} (hz : z ≠ 0) (ht : Algebra.trdeg k E = 3)
    (hi : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)

include hd ht in
theorem split_U (z : A) :
    splitSpan σ (elementU k E z) = overlap (slots σ z) (logSpan k (slots σ z)) := by
  rw [elementU,splitSpan_overlap σ hd,split_W σ ht]

include hd ht hz hi hr

theorem element_dimensions :
    finrank E (elementW k E z) = 4 ∧
      (finrank E (elementU k E z) = 1 ↔ elementW k E z ⊔ timesSpan z (elementW k E z) = ⊤) := by
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hw : finrank E (elementW k E z) = 4 := by
    rw [← splitSpan_rank σ hd,split_W σ ht]
    exact logSpan_four hm hi (slots_nonzero σ hz) hr
  exact ⟨hw,overlap_one (fun _ _ h => mul_left_cancel₀ hz h) hd hw⟩

theorem rank_one_iff_split_U {v : Label → M} {r : M} (hs : r ≠ 0)
    (he : ∀ i, v i^2 = r*slots σ z i) :
    crossRank k v = 1 ↔ v ∈ splitSpan σ (elementU k E z) := by
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  rw [split_U σ hd ht,log_overlap hm hi (slots_nonzero σ hz) hr hs he]

theorem rank_one_of_element (hh : h ∈ elementU k E z) (hn : h ≠ 0)
    (he : ∃ a : E, algebraMap E A a = h^2/z) :
    crossRank k (slots σ h) = 1 := by
  obtain ⟨a,ha⟩ := he
  have hn' : a ≠ 0 := by
    intro he'
    apply div_ne_zero (pow_ne_zero 2 hn) hz
    rw [← ha,he',map_zero]
  have hs := (map_ne_zero_iff _ (algebraMap E M).injective).mpr hn'
  have hv (i) : slots σ h i ^ 2 = algebraMap E M a * slots σ z i := by
    rw [slots,slots,← map_pow,← (σ i).commutes,← map_mul,ha,div_mul_cancel₀ _ hz]
  exact (rank_one_iff_split_U σ hd hz ht hi hr hs hv).mpr (slots_mem σ hh)

theorem element_test [IsAlgClosed M]
    (hw : elementW k E z ⊔ timesSpan z (elementW k E z) = ⊤)
    (hh : h ∈ elementU k E z) (hn : h ≠ 0) :
    (∃ v : Label → M, (∀ i, v i ^ 2 = slots σ z i) ∧ crossRank k v = 1) ↔
      ∃ a : E, algebraMap E A a = h^2/z := by
  have hu := (element_dimensions σ hd hz ht hi hr).2.mpr hw
  constructor
  · rintro ⟨v,hv,hr'⟩
    have he (i) : v i ^ 2 = 1 * slots σ z i := by rw [one_mul,hv]
    exact line_descent σ hd hu hz hh hn
      ((rank_one_iff_split_U σ hd hz ht hi hr one_ne_zero he).mp hr') one_ne_zero he
  · rintro ⟨a,ha⟩
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E M a) (n := 2) (by decide)
    have he (i) : slots σ h i ^ 2 = s^2 * slots σ z i := by
      rw [slots,slots,hs,← map_pow,← (σ i).commutes,← map_mul,ha,div_mul_cancel₀ _ hz]
    have hs' : s ≠ 0 := by
      intro h0
      apply pow_ne_zero 2 (slots_nonzero σ hn 0)
      rw [he,h0]; ring
    let v := s⁻¹ • slots σ h
    have hv (i) : v i ^ 2 = slots σ z i := by
      change (s⁻¹ * slots σ h i)^2 = _
      rw [mul_pow,he,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs')]
    refine ⟨v,hv,(rank_one_iff_split_U σ hd hz ht hi hr one_ne_zero
      (fun i => (hv i).trans (one_mul _).symm)).mpr ?_⟩
    exact Submodule.smul_mem _ _ (slots_mem σ hh)

end Septic
