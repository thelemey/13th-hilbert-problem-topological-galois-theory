import Septic.DominantJacobian
import Septic.VariationFamily
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-! Записка 61, §6. Доминантность на уровне аффинных значений.
Любое соотношение над k проверяется на P=X+∑ tⱼQⱼ. -/
namespace Septic.Dominant
open Polynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n m d : ℕ}
    {f : M[X]} {x : Fin n → M}

noncomputable def family (Q : Fin n → M[X]) (t : Fin n → M) : M[X] :=
  X + ∑ j, C (t j)*Q j

theorem bound (hd : 0 < d) {Q : Fin n → M[X]} (hq : ∀ j, (Q j).natDegree ≤ d)
    (t : Fin n → M) : (family Q t).natDegree ≤ d := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by rw [natDegree_X];omega) ?_
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (hq j)

theorem specialize (Q : Fin n → M[X]) (x t : Fin n → M) (i : Fin n) :
    MvPolynomial.eval t (point x (fun j i => eval (x i) (Q j)) i) =
      eval (x i) (family Q t) := by
  simp [point,family,eval_finset_sum]

variable [CharZero k] [CharZero M]

theorem independent_family (h : Motions.Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) (hn : n ≤ m+d+1) :
    ∃ Q : Fin n → M[X], (∀ j, (Q j).natDegree ≤ d) ∧
      AlgebraicIndependent k (point x (fun j i => eval (x i) (Q j))) := by
  choose D P a b hp h₀ h₁ he using fun j : Fin n =>
    h.tangent_surjective hi hx hd hn (fun i => if i = j then 1 else 0)
  let Q := fun j => P j - C (a j)*X - C (b j)
  refine ⟨Q,?_,independent x _ D ?_⟩
  · intro j
    unfold Q
    rw [natDegree_sub_C]
    exact (natDegree_sub_le _ _).trans (max_le (hp j)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X];omega)))
  · intro i j
    simp only [Q,eval_sub,eval_mul,eval_C,eval_X]
    linear_combination he j i

theorem affine_dense (h : Motions.Family k n m f) (hi : Function.Injective x)
    (hx : ∀ i, eval (x i) f = 0) (hd : 0 < d) (hn : n ≤ m+d+1)
    (g : MvPolynomial (Fin n) k)
    (hg : ∀ P : M[X], P.natDegree ≤ d → MvPolynomial.aeval (fun i => eval (x i) P) g = 0) :
    g = 0 := by
  obtain ⟨Q,hq,ha⟩ := independent_family h hi hx hd hn
  apply ha
  apply MvPolynomial.funext
  intro t
  let φ : A n M →ₐ[k] M := (MvPolynomial.aeval t).restrictScalars k
  have he : φ.comp (MvPolynomial.aeval (point x (fun j i => eval (x i) (Q j)))) =
      MvPolynomial.aeval (fun i => eval (x i) (family Q t)) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact specialize Q x t i
  rw [map_zero,map_zero]
  exact (DFunLike.congr_fun he g).trans (hg _ (bound hd hq t))

end Septic.Dominant
