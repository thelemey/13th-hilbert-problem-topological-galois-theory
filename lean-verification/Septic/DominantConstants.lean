import Septic.DominantCone
import Septic.OpenLinear

/-! Записка 61, §6. Достаточно подстановок с коэффициентами из k.
Координаты параметра в ℙ^{d-1} — коэффициенты при X,...,X^d. -/
namespace Septic.Dominant
open Polynomial
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M] {r d m : ℕ}

def labels (x : Fin (r+1) → M) (d : ℕ) : (Fin d → M) →ₗ[M] (Fin r → M) where
  toFun c i := ∑ j : Fin d, c j*((x i.succ)^(j.val+1)-(x 0)^(j.val+1))
  map_add' c u := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' t c := by ext i; simp [Finset.mul_sum,mul_assoc]

theorem labels_eval (x : Fin (r+1) → M) (P : M[X]) (hp : P.natDegree ≤ d) :
    labels x d (fun j => P.coeff (j.val+1)) = differences (fun i => eval (x i) P) := by
  funext i
  have he (z : M) : eval z P = (∑ j : Fin d, P.coeff (j.val+1)*z^(j.val+1)) + P.coeff 0 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_range_succ']
    simp
    exact (Fin.sum_univ_eq_sum_range (fun j => P.coeff (j+1)*z^(j+1)) d).symm
  simp [labels,differences,he,mul_sub,Finset.sum_sub_distrib]

theorem dominant [CharZero k] [CharZero M]
    {f : M[X]} {x : Fin (r+1) → M} (h : Motions.Family k (r+1) m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hd : 0 < d) (hn : r+1 ≤ m+d+1)
    {g : MvPolynomial (Fin r) k} (hg : g ≠ 0) :
    ∃ c : Fin d → k, c ≠ 0 ∧ labels x d (algebraMap k M ∘ c) ≠ 0 ∧
      MvPolynomial.aeval (labels x d (algebraMap k M ∘ c)) g ≠ 0 := by
  have hr : 0 < r := by have := h.lt; have := h.pos; omega
  let j : Fin r := ⟨0,hr⟩
  let G := MvPolynomial.X j * g
  obtain ⟨q,hq⟩ := linear_substitution (labels x d) (MvPolynomial.map (algebraMap k M) G)
  have he (c : Fin d → M) : MvPolynomial.eval c q = MvPolynomial.aeval (labels x d c) G := by
    rw [hq,MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map]
  have hne : q ≠ 0 := by
    intro hz
    apply mul_ne_zero (MvPolynomial.X_ne_zero j) hg
    apply cone_dense h hi hx hd hn
    intro P hp _ _
    rw [← labels_eval x P hp,← he,hz,map_zero]
  obtain ⟨c,hc⟩ := dense_coefficients k hne
  rw [he,show G = MvPolynomial.X j * g from rfl,map_mul,MvPolynomial.aeval_X] at hc
  have hy : labels x d (algebraMap k M ∘ c) ≠ 0 := by
    intro hz
    rw [hz,Pi.zero_apply,zero_mul] at hc
    exact hc rfl
  refine ⟨c,?_,hy,right_ne_zero_of_mul hc⟩
  intro hz
  have h0 : algebraMap k M ∘ c = 0 := by ext i; simp [hz]
  exact hy (by rw [h0,map_zero])

end
end Septic.Dominant
