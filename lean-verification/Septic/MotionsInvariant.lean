import Septic.MotionsFiniteChart
import Septic.MotionsTheoremTwo

/-! Записка 61. §8. Инвариантность всех двойных отношений и порождение после перехода к конечным значениям. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

open IntermediateField

theorem ratios_combine (hd : a*e-b*c ≠ 0) (x : Fin n → M) (P Q : M[X]) :
    allRatios x (combine a b P Q) (combine c e P Q) = allRatios x P Q := by
  funext u
  simp only [allRatios,ratios,minor_combine]
  rw [mul_mul_mul_comm (a*e-b*c),mul_mul_mul_comm (a*e-b*c) (minor _ _ _ _ _)
    (a*e-b*c),mul_div_mul_left _ _ (mul_ne_zero hd hd)]

theorem ratios_avoid (p : M) (x : Fin n → M) (P Q : M[X]) :
    allRatios x Q (avoid p P Q) = allRatios x P Q := by
  have hh := ratios_combine (a:=0) (b:=1) (c:=1) (e:= -p) (by simp) x P Q
  simpa [avoid,combine,sub_eq_add_neg] using hh

theorem avoid_mem {T : IntermediateField k M}
    (h : ∀ i, ratio x P Q i ∈ T) (p : k) (i : Fin n) :
    ratio x Q (avoid (algebraMap k M p) P Q) i ∈ T := by
  by_cases hi : values x Q i = 0
  · rw [ratio,hi,zero_div];exact zero_mem _
  have he : ratio x Q (avoid (algebraMap k M p) P Q) i =
      (ratio x P Q i - algebraMap k M p)⁻¹ := by
    have hh : eval (x i) Q ≠ 0 := hi
    simp only [ratio,values,avoid,eval_sub,eval_mul,eval_C]
    rw [div_sub' hh,inv_div,mul_comm (eval (x i) Q)]
  rw [he]
  exact inv_mem (sub_mem (h i) (T.algebraMap_mem p))

theorem ratios_of_finite (hh : ∀ u, values x Q u ≠ 0) (i j l u : Fin n) :
    ratios x P Q i j l u =
      ((ratio x P Q u - ratio x P Q i) * (ratio x P Q j - ratio x P Q l)) /
      ((ratio x P Q u - ratio x P Q l) * (ratio x P Q j - ratio x P Q i)) := by
  let w := values x Q
  have he (v b : Fin n) : w v * w b * (ratio x P Q v - ratio x P Q b) = minor x P Q v b := by
    unfold w ratio minor
    field_simp [hh v,hh b]
  have hn := mul_ne_zero (mul_ne_zero (hh u) (hh i)) (mul_ne_zero (hh j) (hh l))
  rw [ratios,← mul_div_mul_left ((ratio x P Q u - ratio x P Q i) * _) _ hn]
  change _ = (w u * w i * (w j * w l) * _) / (w u * w i * (w j * w l) * _)
  rw [mul_mul_mul_comm (w u * w i),he,he,
    show w u * w i * (w j * w l) = w u * w l * (w j * w i) by ring,
    mul_mul_mul_comm (w u * w l),he,he]

end Septic.Motions
