import Septic.VariationLabels
import Septic.MotionsSimple
import Septic.MotionsVelocities

/-! Записка 61, §6. Независимые коэффициенты позволяют реализовать
каждую вариацию разреженной семьи настоящим дифференцированием M/k. -/
namespace Septic.Motions
open Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {n m d : ℕ} {f V : M[X]} {x : Fin n → M} {w : M}
namespace Family
variable (h : Family k n m f)
include h

theorem realize_variation (hv : V.natDegree ≤ m) (hz : eval 0 V = 0) :
    ∃ D : Derivation k M M, diff D f = V := by
  obtain ⟨D,hD⟩ := velocities_surj h.basis.1 (parameters V m)
  refine ⟨D,?_⟩
  ext i
  rw [coeff_diff]
  cases i with
  | zero => rw [h.base,Derivation.map_one_eq_zero,coeff_zero_eq_eval_zero,hz]
  | succ i =>
    by_cases hi : i < m
    · exact congrFun hD ⟨i,hi⟩
    rw [h.top (i+1) (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    split <;> simp

theorem regular_input (hw : eval w f = 0) :
    eval w (critical n f) = w * eval w (derivative f) ∧
    w ≠ 0 ∧ eval w (derivative f) ≠ 0 := by
  have hn : w ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_eval_zero,h.base] at hw
    exact one_ne_zero hw
  refine ⟨by simp [critical,hw],hn,?_⟩
  intro he
  obtain ⟨D,hD⟩ := h.first_direction
  have hh := diff_eval D w f
  rw [hw,map_zero,hD,eval_X,he,zero_mul,add_zero] at hh
  exact hn hh.symm

theorem tangent_surjective (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hd : 0 < d) (hn : n ≤ m+d+1) (y : Fin n → M) :
    ∃ (D : Derivation k M M) (P : M[X]) (α β : M),
      P.natDegree ≤ d ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
      ∀ i, D (x i) + eval (x i) P = y i + α*x i + β := by
  have he := fun i => h.regular_input (hx i)
  have hs : ∀ i, eval (x i) (critical n f) ≠ 0 := by
    intro i
    rw [(he i).1]
    exact mul_ne_zero (he i).2.1 (he i).2.2
  obtain ⟨V,P,u,α,β,hv,hz,hp,h₀,h₁,hu⟩ := Variation.full_differential
    h.critical_zero h.critical_degree h.pos hd hn hi (fun i => (he i).1) hs y
  obtain ⟨D,hD⟩ := h.realize_variation hv hz
  refine ⟨D,P,α,β,hp,h₀,h₁,fun i => ?_⟩
  have hh := diff_eval D (x i) f
  rw [hx i,map_zero,hD] at hh
  have hdi : D (x i) = u i := by
    apply mul_left_cancel₀ (he i).2.2
    rw [(hu i).1]
    exact eq_neg_of_add_eq_zero_right hh.symm
  rw [hdi,(hu i).2]

end Family
end Septic.Motions
