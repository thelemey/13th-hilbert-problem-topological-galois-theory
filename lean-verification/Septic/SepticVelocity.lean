import Septic.RootLabels
import Septic.QuadraticVelocity

/-! Записка 41, §§6, 10. У общей септики нет ненулевого
бесконечно малого проективного движения при изменении a,b,c.
Сравниваем остаток производной по модулю самой септики. -/
namespace Septic
open Polynomial

variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M} {a b c : M}

theorem vanishes_at_seven (hi : Function.Injective x) {p : Polynomial M}
    (hd : p.natDegree ≤ 6) (he : ∀ i, aeval (x i) p = 0) : p = 0 := by
  classical
  by_contra hn
  have hs : (Finset.univ.image x).val ⊆ p.roots := by
    intro z hz
    rw [Finset.mem_val,Finset.mem_image] at hz
    obtain ⟨i,_,rfl⟩ := hz
    apply (mem_roots hn).mpr
    simpa [IsRoot] using he i
  have hc := card_le_degree_of_subset_roots hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ] at hc
  exact (by decide : ¬ Fintype.card Label ≤ 6) (hc.trans hd)

noncomputable def velocityRemainder (d : Derivation k M M) (a b c u v w : M) : Polynomial M :=
  C (c*u-7*v) + C (d c+2*b*u-6*c*v-7*w)*X +
  C (d b+3*a*u-5*b*v-6*c*w)*X^2 + C (d a-4*a*v-5*b*w)*X^3 +
  C (-(4*a*w))*X^4 + C (7*u)*X^6

theorem velocity_remainder_zero (d : Derivation k M M) (hi : Function.Injective x)
    (hr : ∀ i, f a b c (x i) = 0) {u v w : M} (h : ∀ i, d (x i) = u+v*x i+w*x i^2) :
    velocityRemainder d a b c u v w = 0 := by
  apply vanishes_at_seven hi
  · unfold velocityRemainder
    compute_degree!
  intro i
  have he := congrArg d (hr i)
  simp only [f,map_add,d.leibniz,d.leibniz_pow,d.map_one_eq_zero,map_zero,
    smul_eq_mul,nsmul_eq_mul,h] at he
  simp [velocityRemainder]
  have hh := hr i
  unfold f at hh
  linear_combination he - 7*(v+w*x i)*hh

theorem velocity_rigid [CharZero M] (d : Derivation k M M) (hi : Function.Injective x)
    (hr : ∀ i, f a b c (x i) = 0) (ha : a ≠ 0) (hv : QuadraticVelocity d x) :
    ∀ i, d (x i) = 0 := by
  obtain ⟨u,v,w,h⟩ := hv
  have he := velocity_remainder_zero d hi hr h
  have hc (i : ℕ) : (velocityRemainder d a b c u v w).coeff i = 0 := by rw [he,coeff_zero]
  have hh : 7*u = 0 ∧ -(4*a*w) = 0 ∧ c*u-7*v = 0 := by
    have hg := And.intro (hc 6) (And.intro (hc 4) (hc 0))
    simp only [velocityRemainder,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] at hg
    simpa using hg
  have hu := (mul_eq_zero.mp hh.1).resolve_left (by norm_num)
  have hw := (mul_eq_zero.mp (neg_eq_zero.mp hh.2.1)).resolve_left (mul_ne_zero (by norm_num) ha)
  have hv : v = 0 := by simpa [hu] using hh.2.2
  intro i
  simp [h,hu,hv,hw]

end Septic
