import Septic.MotionsRationalLower

/-! Записка 61. §8. Действие обратимой матрицы на паре многочленов, взаимная простота и степень. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}

noncomputable def combine (a b : M) (P Q : M[X]) := C a * P + C b * Q

theorem combine_degree (a b : M) (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (combine a b P Q).natDegree ≤ d := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rwa [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  rwa [natDegree_C,zero_add]

theorem combine_coprime (h : IsCoprime P Q) (hd : a*e-b*c ≠ 0) :
    IsCoprime (combine a b P Q) (combine c e P Q) := by
  obtain ⟨A,B,hAB⟩ := h
  let u := C (a*e-b*c)⁻¹
  have hh : u * (C a * C e - C b * C c) = (1:M[X]) := by
    rw [← map_mul,← map_mul,← map_sub,show u = C (a*e-b*c)⁻¹ from rfl,← map_mul,
      inv_mul_cancel₀ hd,map_one]
  refine ⟨u*(A*C e-B*C c),u*(B*C a-A*C b),?_⟩
  calc
    _ = u * (C a * C e - C b * C c) * (A*P+B*Q) := by unfold combine;ring
    _ = 1 := by rw [hh,hAB,one_mul]

noncomputable def minor (x : Fin n → M) (P Q : M[X]) (i j : Fin n) :=
  values x P i * values x Q j - values x P j * values x Q i

theorem minor_combine (x : Fin n → M) (P Q : M[X]) (a b c e : M) (i j : Fin n) :
    minor x (combine a b P Q) (combine c e P Q) i j = (a*e-b*c)*minor x P Q i j := by
  simp only [minor,values,combine,eval_add,eval_mul,eval_C]
  ring

theorem distinct_of_minor (h : minor x P Q i j ≠ 0) : Distinct P Q :=
  ⟨x i,x j,sub_ne_zero.mp h⟩

theorem minor_self (x : Fin n → M) (P Q : M[X]) (i : Fin n) : minor x P Q i i = 0 :=
  sub_self _

end Septic.Motions
