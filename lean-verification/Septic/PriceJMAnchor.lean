import Septic.PriceJMTriple

/-! Записка 58. §8. Каждое новое значение соседствует по величине с одним из предыдущих. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
    {s : ℕ → Module.End k V} {n i j : ℕ} {c : ℕ → k}

theorem Weight.zero (hw : Weight s n c) (hn : 0 < n) : c 0 = 0 := by
  obtain ⟨v,hv,he⟩ := hw
  have hh := he 0 hn
  rw [X,LinearMap.zero_apply] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_right hv

theorem Weight.anchor [CharZero k] (hw : Weight s n c) (h : Chain s n) (hr : Realized s)
    (hi : i+1 < n) : ∃ j ≤ i, c (i+1) = c j + 1 ∨ c (i+1) = c j - 1 := by
  induction i generalizing c with
  | zero =>
    refine ⟨0,le_rfl,hw.step h hi ?_⟩
    intro ht
    apply hw.neighbours h hr hi
    have hu := ht.zero (by omega)
    simp only [exchange,↓reduceIte] at hu
    exact (hw.zero (by omega)).trans hu.symm
  | succ i ih =>
    by_cases he : Weight s n (exchange c (i+1))
    · obtain ⟨j,hj,hc⟩ := ih he (by omega)
      refine ⟨j,by omega,?_⟩
      simpa only [exchange,↓reduceIte,if_neg (show j ≠ i+1 by omega),
        if_neg (show j ≠ i+1+1 by omega)] using hc
    exact ⟨i+1,le_rfl,hw.step h hi he⟩

theorem Weight.integral [CharZero k] (hw : Weight s n c) (h : Chain s n) (hr : Realized s)
    (hi : i < n) : ∃ z : ℤ, -(i:ℤ) ≤ z ∧ z ≤ (i:ℤ) ∧ c i = z := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact ⟨0,by omega,by omega,by rw [hw.zero hi,Int.cast_zero]⟩
    | succ i =>
      obtain ⟨j,hj,hc⟩ := hw.anchor h hr hi
      obtain ⟨z,h₁,h₂,he⟩ := ih j (by omega) (by omega)
      rcases hc with ha | ha
      · exact ⟨z+1,by omega,by omega,by rw [ha,he,Int.cast_add,Int.cast_one]⟩
      exact ⟨z-1,by omega,by omega,by rw [ha,he,Int.cast_sub,Int.cast_one]⟩

end JM

end Septic.Price
