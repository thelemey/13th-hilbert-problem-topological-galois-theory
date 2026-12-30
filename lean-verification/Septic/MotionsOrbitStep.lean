import Mathlib.Algebra.CharZero.Infinite
import Septic.MotionsOrbitAverage

/-! Записка 61. §6. Выделение инвариантного множителя степени порядка группы в больших степенях. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}

theorem component_mul_homogeneous (Q : MvPolynomial (Fin n) k)
    (h : P.IsHomogeneous b) (a : ℕ) :
    homogeneousComponent (a+b) (Q*P) = homogeneousComponent a Q * P := by
  conv_lhs => rw [← sum_homogeneousComponent Q,sum_mul,map_sum]
  rw [sum_eq_single a]
  · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous a Q).mul h),if_pos rfl]
  · intro l _ hl
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous l Q).mul h),
      if_neg (by omega)]
  intro ha
  rw [mem_range] at ha
  rw [homogeneousComponent_eq_zero a Q (by omega),zero_mul,map_zero]

theorem OrbitCoordinates.reduce [CharZero k] (h : OrbitCoordinates G i S)
    (hf : OrbitFixed G i P) (hp : P.IsHomogeneous (a + Fintype.card G))
    (hs : P ∈ Ideal.span (Set.range (basedForms i S))) :
    ∃ c : S → MvPolynomial (Fin n) k, (∀ p, OrbitFixed G i (c p) ∧ (c p).IsHomogeneous a) ∧
      P = ∑ p : S, c p * p.val := by
  obtain ⟨d,hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  have he := congrArg (basedAverage G i) hd
  rw [hf.average,Fintype.sum_option,map_add,map_sum] at he
  simp only [basedForms,basedAverage_origin,zero_add] at he
  have e : P = ∑ p : S, basedAverage G i (d (some p)) * p.val := by
    rw [← he]
    exact sum_congr rfl fun p _ => (h.fixed p).average_mul _
  let c := fun p : S => basedAverage G i (homogeneousComponent a (basedAverage G i (d (some p))))
  refine ⟨c,fun p => ⟨basedAverage_fixed _ _ _,
    basedAverage_degree _ _ (homogeneousComponent_isHomogeneous _ _)⟩,?_⟩
  have he' := congrArg (homogeneousComponent (a+Fintype.card G)) e
  rw [homogeneousComponent_of_mem hp,if_pos rfl,map_sum] at he'
  have hz := congrArg (basedAverage G i) he'
  rw [hf.average,map_sum] at hz
  rw [hz]
  apply sum_congr rfl
  intro p _
  rw [component_mul_homogeneous _ (h.homogeneous p.property),(h.fixed p).average_mul _]

theorem OrbitCoordinates.threshold [CharZero k] [IsAlgClosed k]
    (h : OrbitCoordinates G i S) : ∃ t : ℕ,
    ∀ a ≥ t, ∀ P : MvPolynomial (Fin n) k, OrbitFixed G i P →
      P.IsHomogeneous (a + Fintype.card G) →
      ∃ c : S → MvPolynomial (Fin n) k, (∀ p, OrbitFixed G i (c p) ∧ (c p).IsHomogeneous a) ∧
        P = ∑ p : S, c p * p.val := by
  obtain ⟨b,hb⟩ := power_variables h.only_origin
  refine ⟨∑ j, b j,fun a ha P hf hp => h.reduce hf hp (high_form hb ?_ hp)⟩
  exact lt_of_le_of_lt ha (Nat.lt_add_of_pos_right Fintype.card_pos)

end Septic.Motions
