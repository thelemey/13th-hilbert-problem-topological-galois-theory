import Septic.QuarticMotionFinitePoint

/-! Записка 62. §8. Целость нормированных функций из степеней идеала точки. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A : Subalgebra k M}
    {I : Ideal A} {e : A →ₐ[k] k} {R : IntermediateField k M}
    {h : M} {x y : A} {m n : ℕ}
variable {V : ValuationSubring M} {σ : R →+* Resid V}

omit [Algebra k M] in
theorem reduces_mem {y : M} {b : Resid V} (hr : Reduces V y b) : y ∈ V := by
  obtain ⟨a,rfl,_⟩ := hr
  exact a.property

omit [Algebra k M] in
theorem order_drop {y : M} (hn : h ≠ 0) (hz : Reduces V h 0)
    (hy : y / h^(n+1) ∈ V) : Reduces V (y / h^n) 0 := by
  have hh : ∃ t, Reduces V (y / h^(n+1)) t := ⟨_,⟨_,hy⟩,rfl,rfl⟩
  obtain ⟨t,ht⟩ := hh
  have he := ht.mul hz
  rw [pow_succ,← div_div,div_mul_cancel₀ _ hn,mul_zero] at he
  exact he

theorem ideal_ratio (hb : ∀ a : A, (a : M) ∈ V)
    (hi : ∀ a ∈ I, (a : M) / h ∈ V) (hx : x ∈ I^n) : (x : M) / h^n ∈ V := by
  induction n generalizing x with
  | zero => rw [pow_zero,div_one];exact hb _
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb' => ?_) (fun a b ha hb' => ?_)
    · change (a : M)*b / _ ∈ V
      rw [pow_succ,← div_mul_div_comm]
      exact mul_mem (ih ha) (hi b hb')
    change ((a : M)+b) / _ ∈ V
    rw [add_div]
    exact add_mem ha hb'

end Septic.QuarticMotion
