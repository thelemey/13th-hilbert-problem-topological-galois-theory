import Septic.MotionsFamily

/-! Записка 61. §§3–5. Перенос общей семьи и её линеаризации при алгебраическом расширении поля. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {A : Type} [Field A] [Algebra M A] [Algebra k A] [IsScalarTower k M A]

theorem Family.lift [Algebra.IsAlgebraic M A] (h : Family k n m f) :
    Family k n m (f.map (algebraMap M A)) := by
  refine ⟨h.pos,h.lt,?_,?_,?_⟩
  · rw [coeff_map,h.base,map_one]
  · intro i hi
    rw [coeff_map,h.top i hi]
    split <;> simp
  let j := IsScalarTower.toAlgHom k M A
  have he : parameters (f.map (algebraMap M A)) m = j ∘ parameters f m :=
    by funext i;rw [parameters,coeff_map];rfl
  rw [he]
  apply (h.basis.1.map' j.injective).isTranscendenceBasis_of_trdeg_le_of_finite
  rw [← trdeg_add_eq k M (A:=A),trdeg_eq_zero (R:=M),add_zero,h.basis.cardinalMk_eq_trdeg]

omit [IsScalarTower k M A] in
theorem lift_coefficients {d : Derivation k A A} (h : ∀ a, d (algebraMap M A a) = algebraMap M A (D a)) (P : M[X]) :
    diff d (P.map (algebraMap M A)) = (diff D P).map (algebraMap M A) := by
  ext i
  rw [coeff_diff,coeff_map,coeff_map,coeff_diff,h]

omit [Algebra k M] [Algebra k A] [IsScalarTower k M A] in
theorem lift_critical (n : ℕ) (f : M[X]) :
    critical n (f.map (algebraMap M A)) = (critical n f).map (algebraMap M A) := by
  ext i
  rw [critical_coeff,coeff_map,coeff_map,critical_coeff,map_mul,map_sub,map_natCast,map_natCast]

omit [IsScalarTower k M A] in
theorem lift_flow {d : Derivation k A A} (h : ∀ a, d (algebraMap M A a) = algebraMap M A (D a)) (n : ℕ) (f P : M[X]) :
    flow d n (f.map (algebraMap M A)) (P.map (algebraMap M A)) =
      (flow D n f P).map (algebraMap M A) := by
  rw [flow_apply,flow_apply,lift_critical,lift_coefficients h,lift_coefficients h,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    map_X,derivative_map]

end Septic.Motions
