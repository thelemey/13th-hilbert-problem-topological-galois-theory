import Septic.DominantFamily

/-! Записка 61, §6. В факторе по константам берём координаты yᵢ-y₀.
Исключаем нулевой вектор прежде, чем переходить к проективным классам. -/
namespace Septic.Dominant
open MvPolynomial
variable {k M : Type} [Field k] [Field M] [Algebra k M] {r d m : ℕ}

def differences (y : Fin (r+1) → M) (i : Fin r) : M := y i.succ-y 0

noncomputable def pull (k : Type) [Field k] (r : ℕ) :
    MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin (r+1)) k :=
  aeval (fun i : Fin r => X i.succ-X 0)

theorem pull_injective (k : Type) [Field k] (r : ℕ) : Function.Injective (pull k r) := by
  let ψ := aeval (R := k) (Fin.cases (0 : MvPolynomial (Fin r) k) X)
  have he : ψ.comp (pull k r) = AlgHom.id k _ := by
    ext i
    simp [ψ,pull]
  exact Function.LeftInverse.injective (g := ψ) (f := pull k r)
    (fun p => DFunLike.congr_fun he p)

theorem pull_eval (y : Fin (r+1) → M) (g : MvPolynomial (Fin r) k) :
    aeval y (pull k r g) = aeval (differences y) g := by
  have he : (aeval y).comp (pull k r) = aeval (differences y) := by
    ext i
    simp [pull,differences]
  exact DFunLike.congr_fun he g

open Polynomial in
theorem cone_dense [CharZero k] [CharZero M]
    {f : M[X]} {x : Fin (r+1) → M} (h : Motions.Family k (r+1) m f)
    (hi : Function.Injective x) (hx : ∀ i, Polynomial.eval (x i) f = 0)
    (hd : 0 < d) (hn : r+1 ≤ m+d+1)
    (g : MvPolynomial (Fin r) k)
    (hg : ∀ P : M[X], P.natDegree ≤ d → P.coeff 0 = 0 →
      differences (fun i => Polynomial.eval (x i) P) ≠ 0 →
      MvPolynomial.aeval (differences (fun i => Polynomial.eval (x i) P)) g = 0) : g = 0 := by
  have hr : 0 < r := by have := h.lt; have := h.pos; omega
  let j : Fin r := ⟨0,hr⟩
  let G := MvPolynomial.X j * g
  have he : pull k r G = 0 := by
    apply affine_dense h hi hx hd hn
    intro P hp
    rw [pull_eval]
    let Q := P-Polynomial.C (P.coeff 0)
    have hq : Q.natDegree ≤ d := by unfold Q; rwa [natDegree_sub_C]
    have hs : differences (fun i => Polynomial.eval (x i) P) =
        differences (fun i => Polynomial.eval (x i) Q) := by
      funext i
      simp [Q,differences]
    rw [hs]
    unfold G
    rw [map_mul,MvPolynomial.aeval_X]
    by_cases hz : differences (fun i => Polynomial.eval (x i) Q) = 0
    · simp [hz]
    rw [hg Q hq (by simp [Q]) hz,mul_zero]
  have hz : G = 0 := pull_injective k r (he.trans (map_zero _).symm)
  exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)

end Septic.Dominant
