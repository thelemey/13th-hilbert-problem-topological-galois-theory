import Septic.RadicalDegree

/-! Записка 43, §6. Деление на выбранный радикал в каждом блоке
сохраняет независимость оставшихся классов. -/
namespace Septic
open Finset

variable {ι κ F : Type} [Field F] {a : ι → F}

theorem IndependentSquares.ne (h : IndependentSquares a) (i : ι) : a i ≠ 0 := by
  simpa using h.nonzero {i}

theorem IndependentSquares.protected (h : IndependentSquares a)
    (b : κ → ι) {i : ι} (hi : ∀ j, b j ≠ i) (s : Finset ι) (his : i ∈ s)
    (t : Finset κ) :
    ¬IsSquare ((∏ z ∈ s, a z)*(∏ j ∈ t, a (b j))) := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using h s ⟨i,his⟩
  | @insert j t hj ih =>
    rw [prod_insert hj]
    intro he
    by_cases hz : b j ∈ s
    · apply ih (s.erase (b j)) (mem_erase.mpr ⟨(hi j).symm,his⟩)
      apply remove_square_factor (h.ne (b j))
      rw [← mul_prod_erase s a hz] at he
      convert he using 1
      ring
    · apply ih (insert (b j) s) (mem_insert_of_mem his)
      rw [prod_insert hz]
      convert he using 1
      ring

theorem IndependentSquares.ratios (h : IndependentSquares a) (u : κ ↪ ι)
    (b : κ → ι) (hd : ∀ i j, b j ≠ u i) :
    IndependentSquares (fun i => a (u i)/a (b i)) := by
  intro s hs he
  rw [prod_div_distrib] at he
  obtain ⟨i,hi⟩ := hs
  have hn : (∏ j ∈ s, a (b j)) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => h.ne (b j))
  apply h.protected b (hd i) (s.map u) (mem_map.mpr ⟨i,hi,rfl⟩) s
  rw [prod_map]
  have hh := he.mul (IsSquare.mul_self (∏ j ∈ s, a (b j)))
  rw [← mul_assoc,div_mul_cancel₀ _ hn] at hh
  exact hh

end Septic
