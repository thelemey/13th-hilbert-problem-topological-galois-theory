import Septic.VariationDivision
import Mathlib.LinearAlgebra.Lagrange

/-! Записка 61, §6. Сюръективность на скоростях значений при P=X.
Масштаб и сдвиг на выходе записаны как α xᵢ + β. -/
namespace Septic.Variation
open Polynomial
variable {M : Type} [Field M] {m d n : ℕ} {R f : M[X]} {x : Fin n → M}

theorem prescribe (hr : R.eval 0 ≠ 0) (hm : R.natDegree = m) (hm' : 0 < m)
    (hd : 0 < d) (hn : n ≤ m+d+1) (hi : Function.Injective x) (y : Fin n → M) :
    ∃ Q U : M[X], Q.natDegree ≤ d ∧ U.natDegree < m ∧
      ∀ i, eval (x i) R * eval (x i) Q - (x i)^2*eval (x i) U = eval (x i) R*y i := by
  let r := fun i => eval (x i) R*y i
  let Y := Lagrange.interpolate Finset.univ x r
  have hy : Y.natDegree ≤ m+d := by
    by_cases hz : Y = 0
    · simp [hz]
    have he : Y.degree < (n : WithBot ℕ) := by
      simpa using Lagrange.degree_interpolate_lt r (hi.injOn (s := ↑(Finset.univ : Finset (Fin n))))
    have := (natDegree_lt_iff_degree_lt hz).mpr he
    omega
  obtain ⟨Q,U,hq,hu,he⟩ := solve hr hm hm' hd hy
  refine ⟨Q,U,hq,hu,fun i => ?_⟩
  have hh := congrArg (eval (x i)) he
  rw [eval_sub,eval_mul,eval_mul,eval_pow,eval_X] at hh
  exact hh.trans (Lagrange.eval_interpolate_at_node r hi.injOn (Finset.mem_univ _))

theorem remove_affine (Q : M[X]) (hd : 0 < d) (hq : Q.natDegree ≤ d) :
    ∃ (P : M[X]) (α β : M), P.natDegree ≤ d ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
      ∀ z, eval z P = eval z Q + α*z + β := by
  let P := Q-C (Q.coeff 1)*X-C (Q.coeff 0)
  refine ⟨P,-Q.coeff 1,-Q.coeff 0,?_,?_,?_,?_⟩
  · unfold P
    rw [natDegree_sub_C]
    exact (natDegree_sub_le _ _).trans (max_le hq
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X];omega)))
  · simp [P]
  · simp [P]
  · intro z
    simp [P]
    ring

theorem full_differential (hr : R.eval 0 ≠ 0) (hm : R.natDegree = m) (hm' : 0 < m)
    (hd : 0 < d) (hn : n ≤ m+d+1) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) R = x i*eval (x i) (derivative f))
    (hs : ∀ i, eval (x i) R ≠ 0) (y : Fin n → M) :
    ∃ (V P : M[X]) (u : Fin n → M) (α β : M),
      V.natDegree ≤ m ∧ eval 0 V = 0 ∧ P.natDegree ≤ d ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
      ∀ i, eval (x i) (derivative f)*u i = -eval (x i) V ∧
        u i + eval (x i) P = y i + α*x i + β := by
  obtain ⟨Q,U,hq,hu,he⟩ := prescribe hr hm hm' hd hn hi y
  obtain ⟨P,α,β,hp,h₀,h₁,hp'⟩ := remove_affine Q hd hq
  refine ⟨X*U,P,fun i => y i - eval (x i) Q,α,β,?_,by simp,hp,h₀,h₁,fun i => ⟨?_,?_⟩⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_X]
    omega
  · have hh := he i
    rw [hx i] at hh
    have hne := hs i
    rw [hx i] at hne
    rw [eval_mul,eval_X]
    apply mul_left_cancel₀ (left_ne_zero_of_mul hne)
    linear_combination -hh
  · rw [hp']
    ring

end Septic.Variation
