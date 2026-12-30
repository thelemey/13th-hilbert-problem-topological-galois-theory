import Septic.MotionsMobius

/-! Записка 61. §8. Нормировка тройки в однородных координатах с сохранением возможных совпадений значений. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

structure Frame (x : Fin n → M) (P Q : M[X]) (i j l : Fin n) : Prop where
  ji : minor x P Q j i ≠ 0
  jl : minor x P Q j l ≠ 0
  il : minor x P Q i l ≠ 0

noncomputable def chart (x : Fin n → M) (P Q : M[X]) (i j l : Fin n) :=
  combine (values x Q i * minor x P Q j l) (-(values x P i) * minor x P Q j l) P Q

noncomputable def ratios (x : Fin n → M) (P Q : M[X]) (i j l u : Fin n) :=
  (minor x P Q u i * minor x P Q j l) / (minor x P Q u l * minor x P Q j i)

theorem chart_value (x : Fin n → M) (P Q : M[X]) (i j l u : Fin n) :
    values x (chart x P Q i j l) u = minor x P Q u i * minor x P Q j l := by
  simp only [values,chart,combine,eval_add,eval_mul,eval_C,minor]
  ring

theorem chart_degree (x : Fin n → M) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (i j l : Fin n) : (chart x P Q i j l).natDegree ≤ d := combine_degree _ _ hp hq

theorem chart_ratio (x : Fin n → M) (P Q : M[X]) (i j l : Fin n) :
    ratio x (chart x P Q i j l) (chart x P Q l j i) = ratios x P Q i j l := by
  funext u
  rw [ratio,chart_value,chart_value,ratios]

namespace Frame
variable (h : Frame x P Q i j l)
include h

theorem determinant :
    values x Q i * minor x P Q j l * (-(values x P l) * minor x P Q j i) -
      -(values x P i) * minor x P Q j l * (values x Q l * minor x P Q j i) ≠ 0 := by
  convert mul_ne_zero (mul_ne_zero h.il h.jl) h.ji using 1
  unfold minor
  ring

theorem coprime (hc : IsCoprime P Q) :
    IsCoprime (chart x P Q i j l) (chart x P Q l j i) := combine_coprime hc h.determinant

theorem distinct : Distinct (chart x P Q i j l) (chart x P Q l j i) := by
  apply distinct_of_minor (x:=x) (i:=j) (j:=i)
  rw [chart,chart,minor_combine]
  exact mul_ne_zero h.determinant h.ji

theorem anchors :
    let A := values x (chart x P Q i j l)
    let B := values x (chart x P Q l j i)
    A i = 0 ∧ B i ≠ 0 ∧ A j = B j ∧ B j ≠ 0 ∧ A l ≠ 0 ∧ B l = 0 := by
  have hh : minor x P Q l i ≠ 0 := by
    rw [show minor x P Q l i = -minor x P Q i l by unfold minor;ring]
    exact neg_ne_zero.mpr h.il
  simp only [chart_value,minor_self,zero_mul]
  exact ⟨trivial,mul_ne_zero h.il h.ji,mul_comm _ _,mul_ne_zero h.jl h.ji,mul_ne_zero hh h.jl,trivial⟩

end Frame

end Septic.Motions
