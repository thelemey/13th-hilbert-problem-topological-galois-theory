import Septic.QuarticMotionFlat
import Septic.QuarticMotionPolynomial
import Septic.BranchDerivation

/-! Записка 62. §4. Перенос аффинных скоростей сопряжением с произвольной перестановкой меток. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

theorem quartic_map {N : Type} [Field N] (σ : M →+* N) (t : M) :
    σ (eval t (quartic u v w)) = eval (σ t) (quartic (σ u) (σ v) (σ w)) := by
  simp [quartic,poly]

theorem conjugate_flat (hx : RootLabels a b z x) (σ : M ≃ₐ[k] M)
    (ha : σ a = a) (hb : σ b = b) (hz : σ z = z)
    (h : Flat D (values x (quartic u v w))) :
    Flat (Diagram.pullDerivative σ D)
      (values x (quartic (σ.symm u) (σ.symm v) (σ.symm w))) := by
  obtain ⟨r,t,h⟩ := h
  refine ⟨σ.symm r,σ.symm t,fun l => ?_⟩
  have hh : Septic.f a b z (σ (x l)) = 0 := by
    simpa [Septic.f,ha,hb,hz] using congrArg σ (hx.roots l)
  obtain ⟨j,hj⟩ := hx.all _ hh
  let y := values x (quartic (σ.symm u) (σ.symm v) (σ.symm w)) l
  have he : σ y = values x (quartic u v w) j := by
    simp [y,values,quartic,poly,hj]
  change σ.symm (D (σ y)) = σ.symm r * y + σ.symm t
  rw [he,h,← he,map_add,map_mul,AlgEquiv.symm_apply_apply]

theorem fix_parameters (σ : M ≃ₐ[k] M) (ha : σ a = a) (hb : σ b = b) (hz : σ z = z)
    (i : Fin 3) : σ (parameters (septic a b z) 3 i) = parameters (septic a b z) 3 i := by
  fin_cases i <;> norm_num [parameters,septic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one,ha,hb,hz]

end Septic.QuarticMotion
