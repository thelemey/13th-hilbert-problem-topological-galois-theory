import Septic.FinitePole
import Septic.InfinitePole

/-! Записка 44, лемма 2 в произвольной исходной координате.
Точка ∞ кодируется значением none, конечный полюс — some z. -/
namespace Septic
open Polynomial
variable {M : Type} [Field M] {x : Label → M} {a b c d : M}

noncomputable def pole (c d : M) : Option M :=
  open Classical in if c = 0 then none else some (-d/c)

def HamiltonPole (x : Label → M) (z : Option M) : Prop :=
  ∃ a b c d : M, a*d - b*c ≠ 0 ∧ (∀ i, c*x i+d ≠ 0) ∧
    Hamilton (fractional a b c d ∘ x) ∧ pole c d = z

def Hamiltonian (x : Label → M) : Prop := ∃ z, HamiltonPole x z

def HessianDouble (P : M[X]) : Option M → Prop
  | none => (hessian7 P).natDegree ≤ 8
  | some z => eval z P ≠ 0 ∧ eval z (hessian7 P) = 0 ∧ eval z (derivative (hessian7 P)) = 0

theorem finite_expansion (hc : c ≠ 0) {t : M} (hn : c*t+d ≠ 0) :
    -d/c-t ≠ 0 ∧ fractional a b c d t = a/c + ((a*d-b*c)/c^2)*(-d/c-t)⁻¹ := by
  have he : -d/c-t = -(c*t+d)/c := by field_simp; ring
  rw [he]
  refine ⟨div_ne_zero (neg_ne_zero.mpr hn) hc,?_⟩
  unfold fractional
  rw [inv_div,div_neg]
  field_simp [hc,hn]
  simp only [div_eq_mul_inv]
  linear_combination a * inv_mul_cancel₀ hn

theorem hamilton_pole_double [CharZero M] {z : Option M} (h : HamiltonPole x z) :
    HessianDouble (sevenPolynomial x) z := by
  classical
  obtain ⟨a,b,c,d,hd,hn,h,rfl⟩ := h
  by_cases hc : c = 0
  · subst c
    have hm : a*d ≠ 0 := by simpa using hd
    have he : fractional a b 0 d ∘ x = fun i => b/d+(a/d)*x i := by
      funext i; simp [fractional,div_eq_mul_inv]; ring
    rw [he] at h
    rw [pole,if_pos rfl]
    exact infinite_pole (div_ne_zero (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)) h
  · have he := fun i => finite_expansion (a := a) (b := b) hc (hn i)
    have hx : fractional a b c d ∘ x =
        fun i => a/c + ((a*d-b*c)/c^2)*(-d/c-x i)⁻¹ := funext fun i => (he i).2
    rw [hx] at h
    rw [pole,if_neg hc]
    refine ⟨?_,finite_pole (fun i => (he i).1) (div_ne_zero hd (pow_ne_zero _ hc)) h⟩
    simp only [sevenPolynomial,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (he i).1

theorem finite_hamilton_poles [CharZero M] (hi : Function.Injective x) :
    Set.Finite {z | HamiltonPole x z} := by
  have hf := finite_setOf_isRoot (hessian_not_zero hi)
  apply ((hf.image (some : M → Option M)).insert none).subset
  rintro (_|z) hz
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨z,(hamilton_pole_double hz).2.1,rfl⟩

end Septic
