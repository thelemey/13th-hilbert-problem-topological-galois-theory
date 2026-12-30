import Septic.MotionsFamily
import Septic.RootLabels

/-! Записка 61. §2. От общей разреженной семьи к септике Гамильтона над полем степени трансцендентности три. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {a b c : M}
    {x : Label → M} {P : M[X]} {i j : Label}

theorem hamilton (hi : AlgebraicIndependent k ![a,b,c]) (ht : Algebra.trdeg k M = 3) :
    Family k 7 3 (septic a b c) := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · simp [septic]
  · intro l hl
    have h₀ : l ≠ 0 := by omega
    have h₁ : 1 ≠ l := by omega
    have h₂ : l ≠ 2 := by omega
    have h₃ : l ≠ 3 := by omega
    simp [septic,coeff_X_pow,coeff_X,coeff_C_mul,coeff_one,h₀,h₁,h₂,h₃]
  let e : Fin 3 → Fin 3 := ![2,1,0]
  have hinj : Function.Injective e := by decide
  have he : parameters (septic a b c) 3 = ![a,b,c] ∘ e := by
    funext l
    fin_cases l <;> norm_num [parameters,septic,e,coeff_C_mul,coeff_one,coeff_X_pow]
    rfl
  rw [he]
  exact (hi.comp e hinj).isTranscendenceBasis_of_trdeg_le_of_finite
    (by rw [ht,Cardinal.mk_fin];norm_num)

theorem hamilton_roots (hx : RootLabels a b c x) (l : Label) :
    eval (x l) (septic a b c) = 0 := by
  rw [← coe_aeval_eq_eval,eval_septic,hx.roots]

end Septic.Motions
