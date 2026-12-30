import Septic.QuarticMotionDescent

/-! Записка 62. §4. Нормировка по любой ненулевой координате скорости. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

omit hf hx hd hy hs [CharZero M] [IsAlgClosed k] in
theorem parameter_order (a b z : M) : parameters (septic a b z) 3 = ![z,b,a] := by
  funext i
  fin_cases i <;> norm_num [parameters,septic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

omit hx hy hs [IsAlgClosed k] in
theorem pivot : ∃ e : Fin 3, D (parameters (septic a b z) 3 e) ≠ 0 := by
  by_contra! h
  exact hd (derivation_zero_of_basis hf.basis D h)

omit hd in
theorem chart_iff {e : Fin 3} (he : D (parameters (septic a b z) 3 e) ≠ 0)
    {F : IntermediateField k M} (ha : a ∈ F) (hb : b ∈ F) (hz : z ∈ F) :
    (∀ i, D (parameters (septic a b z) 3 i) / D (parameters (septic a b z) 3 e) ∈ F) ↔
      u ∈ F ∧ v ∈ F ∧ w ∈ F := by
  let c := D (parameters (septic a b z) 3 e)
  let d := c⁻¹ • D
  have he' : d (parameters (septic a b z) 3 e) = 1 := inv_mul_cancel₀ he
  have hd' : d ≠ 0 := by
    intro h
    rw [h] at he'
    exact zero_ne_one he'
  have hs' (l : Label) : d (normed (values x (quartic u v w)) 0 1 l) = 0 := by
    rw [show d = c⁻¹ • D from rfl,Derivation.smul_apply,hs,smul_zero]
  have hh := normalized_iff hf hx hd' hy hs' he' ha hb hz
  simpa only [d,c,Derivation.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh

end Septic.QuarticMotion
