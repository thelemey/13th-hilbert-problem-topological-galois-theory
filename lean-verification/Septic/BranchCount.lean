import Septic.SeriesSwap
import Mathlib.Algebra.Polynomial.Roots

/-! Полнота списка ветвей следует из оценки числа корней над
целостным кольцом. Метки none и some none соответствуют слиянию. -/
namespace Septic.Curve
open Polynomial

abbrev Slots (m : ℕ) := Option (Option (Fin m))

theorem exhaustive {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι]
    {P : R[X]} (hn : P ≠ 0) (hd : P.natDegree ≤ Fintype.card ι)
    {r : ι → R} (hi : Function.Injective r) (hr : ∀ i, P.eval (r i) = 0)
    {z : R} (hz : P.eval z = 0) : z ∈ Set.range r := by
  classical
  let S := Finset.univ.image r
  by_contra he
  have hnz : z ∉ S := by simpa [S] using he
  have ht : (insert z S).val ⊆ P.roots := by
    intro w hw
    apply (mem_roots hn).mpr
    rcases Finset.mem_insert.mp (show w ∈ insert z S from hw) with rfl | hw
    · exact hz
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact hr i
  have hc := (card_le_degree_of_subset_roots ht).trans hd
  rw [Finset.card_insert_of_notMem hnz,show S.card = Fintype.card ι from
    (Finset.card_image_of_injective _ hi).trans Finset.card_univ] at hc
  omega

theorem slots_card (m : ℕ) : Fintype.card (Slots m) = m+2 := by
  simp [Slots]

theorem trinomial_exhaustive {R : Type} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 0 < m) {t : R} {r : Slots m → R} (hi : Function.Injective r)
    (hr : ∀ i, r i^(m+2) - r i^2 + t = 0)
    {z : R} (hz : z^(m+2) - z^2 + t = 0) : z ∈ Set.range r := by
  let P := X^(m+2) - (X^2 - C t)
  have hn : P ≠ 0 := (trinomial_monic (by omega : 2 < m+2) t).ne_zero
  have hd : P.natDegree ≤ Fintype.card (Slots m) := by
    rw [slots_card]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_sub_le _ _).trans ?_))
    · rw [natDegree_X_pow]
    · rw [natDegree_X_pow,natDegree_C]
      omega
  apply exhaustive hn hd hi
  · intro i
    simpa [P,sub_sub_eq_add_sub,sub_add_eq_add_sub] using hr i
  · simpa [P,sub_sub_eq_add_sub,sub_add_eq_add_sub] using hz

end Septic.Curve
