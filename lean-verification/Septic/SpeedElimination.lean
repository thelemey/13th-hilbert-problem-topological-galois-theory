import Septic.LinearSpeed
import Septic.FixedPointsVelocity

/-! Записка 49, предложение 3. Из предполагаемой проективной скорости
правой стрелки исключаем все пять столбцов над меньшим полем. -/
namespace Septic.Control
open Finset
variable {M N : Type} [Field M] [Field N] [Algebra M N]
    {t r : Label → M} {v u : Label → N} {p q : M}

theorem eliminate (hi : AlgebraicIndependent M v)
    (hu : ∀ i, AtRest v (u i) (r i)) (ht : Function.Injective t)
    (a : Fin 5 → Label → M) (h0 : ∀ i, a 0 i = 1) (h1 : ∀ i, a 1 i = t i)
    (b : Fin 5 → N) {m : N} (hm : m ≠ 0)
    (he : ∀ i, m*(v i*u i) = ∑ j, b j * algebraMap M N (a j i)) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ r i = 0 ∧ r j = 0 ∧ r l = 0 := by
  obtain ⟨c,hc,h⟩ := annihilator_five a
  let φ := algebraMap M N
  have hh : ∑ i, v i*(u i*φ (c i)) = 0 := by
    apply mul_left_cancel₀ hm
    rw [mul_zero,mul_sum]
    calc
      _ = ∑ i, ∑ j, b j * φ (c i*a j i) := by
        apply sum_congr rfl
        intro i _
        rw [← mul_assoc (v i),← mul_assoc,he,sum_mul]
        apply sum_congr rfl
        intro j _
        rw [map_mul,mul_comm (φ (c i)),mul_assoc]
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro j _
        rw [← mul_sum,← map_sum,h,map_zero,mul_zero]
  have hz := first_order hi (fun i => (hu i).mul (AtRest.scalar v (c i))) hh
  obtain ⟨i,j,l,hij,hil,hjl,hc₁,hc₂,hc₃⟩ := three_support ht hc
    (by simpa only [h0,mul_one] using h 0) (by simpa only [h1] using h 1)
  exact ⟨i,j,l,hij,hil,hjl,(mul_eq_zero.mp (hz i)).resolve_right hc₁,
    (mul_eq_zero.mp (hz j)).resolve_right hc₂,(mul_eq_zero.mp (hz l)).resolve_right hc₃⟩

theorem three_stationary {k : Type} [Field k] [Algebra k N] [CharZero N]
    (hi : AlgebraicIndependent M v) (hu : ∀ i, AtRest v (u i) (r i))
    (ht : Function.Injective t) (hp : ∀ i, t i-p ≠ 0) (hq : ∀ i, t i-q ≠ 0)
    (hne : p-q ≠ 0) (δ : Derivation k N N)
    (hd : ∀ i, δ (algebraMap M N (t i)) = v i*u i)
    (hv : QuadraticVelocity δ
      (criticalImage (algebraMap M N p) (algebraMap M N q) (algebraMap M N ∘ t))) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ r i = 0 ∧ r j = 0 ∧ r l = 0 := by
  let φ := algebraMap M N
  let P := φ p
  let Q := φ q
  obtain ⟨A,B,C,H⟩ := hv
  let a : Fin 5 → Label → M :=
    ![fun _ => 1,t,fun i => (t i)^2,fun i => (t i-p)⁻¹,fun i => (t i-q)⁻¹]
  let b := ![-2*Q*δ P+2*P*δ Q+A*(P^2-3*P*Q+3*Q^2)+B*P*Q+C*(Q^2-3*Q*P+3*P^2),
    2*δ P-2*δ Q+A*(P-3*Q)-B*(P+Q)+C*(Q-3*P),A+B+C,A*(P-Q)^3,C*(Q-P)^3]
  have hh {x y : M} (h : x-y ≠ 0) : φ x-φ y ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero_iff φ φ.injective).mpr h
  refine eliminate hi hu ht a (fun _ => rfl) (fun _ => rfl) b
    (mul_ne_zero (show (2:N) ≠ 0 by norm_num) (hh hne)) (fun i => ?_)
  rw [← hd]
  have he := expanded_equation δ (hh (hp i)) (hh (hq i)) (H i)
  simp only [a,b,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_pow,map_one,mul_one,map_inv₀,map_sub,
    ← add_assoc]
  exact he

end Septic.Control
