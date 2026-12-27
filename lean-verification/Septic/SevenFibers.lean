import Septic.FiberParity

/-! Записка 45, §§2–3. Из степеней семи слоёв и ограничения
Римана–Гурвица на их вклад следует (2). Обе геометрические
предпосылки оставлены явными. -/
namespace Septic
open Finset
open scoped WithZero
variable {ι M : Type} [Field M] {s : Finset ι} {t y : Label → M} {p q c : M}
    {v : ι → Valuation M ℤᵐ⁰} {d e g : ℕ}

noncomputable def oddCount (v : Valuation M ℤᵐ⁰) (t : Label → M) (p : M) : ℕ :=
  ∑ i, fiberMult v p (t i) % 2

theorem oddCount_le_one {w : Valuation M ℤᵐ⁰} (hw : SeparatedValues w t)
    (hp : ∀ i, t i-p ≠ 0) : oddCount w t p ≤ 1 := by
  obtain ⟨i,hi⟩ := hw.support hp
  unfold oddCount
  rw [sum_eq_single i]
  · omega
  · intro j _ hj
    rw [hi j hj]
    rfl
  · simp

structure FiberBounds (s : Finset ι) (v : ι → Valuation M ℤᵐ⁰)
    (t : Label → M) (p : M) (d g : ℕ) : Prop where
  degree : ∀ i, ∑ P ∈ s, fiberMult (v P) p (t i) = d
  ramification : 0 < d →
    (∑ P ∈ s, ∑ i, (fiberMult (v P) p (t i)-1)) + 2 ≤ 2*g + 2*d

theorem FiberBounds.seven (h : FiberBounds s v t p d g) (hd : 0 < d) :
    3*d+4 ≤ 4*g + ∑ P ∈ s, oddCount (v P) t p := by
  have he : ∑ P ∈ s, ∑ i, fiberMult (v P) p (t i) = 7*d := by
    rw [sum_comm]
    simp [h.degree,Label]
  have hl : ∑ P ∈ s, ∑ i, fiberMult (v P) p (t i) ≤
      2 * (∑ P ∈ s, ∑ i, (fiberMult (v P) p (t i)-1)) +
      ∑ P ∈ s, oddCount (v P) t p := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro P _
    rw [oddCount,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hr := h.ramification hd
  omega

theorem BranchFiber.hurwitz_bound (h : BranchFiber y t p q c)
    (hv : ∀ P ∈ s, SeparatedValues (v P) t)
    (hp : FiberBounds s v t p d g) (hq : FiberBounds s v t q e g) (hn : 0 < d+e) :
    3*(d+e)+8 ≤ 8*g + 2 * ∑ P ∈ s, oddCount (v P) t p := by
  by_cases he : e ≤ d
  · have hh := hp.seven (by omega)
    omega
  · have ht : ∑ P ∈ s, oddCount (v P) t p = ∑ P ∈ s, oddCount (v P) t q :=
      sum_congr rfl fun P hP => sum_congr rfl fun i _ => h.fiber_parity (hv P hP) i
    have hh := hq.seven (by omega)
    omega

end Septic
