import Septic.HassePairings

/-! Записка 55. §3. Ограниченность обеих свёрток на целых аргументах и точность на семнадцатых степенях. -/
namespace Septic.HasseWitt
open Finset Matrix Frobenius
open scoped Classical
variable {M N : Type} [Field M] [Field N] {four : Bool}
    {W : Label → Label → M} {i j : Label}
open Pic
variable {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}

theorem integral_det {n : Type} [Fintype n] [DecidableEq n] (w : Place k M) (A : Matrix n n M)
    (h : ∀ a i, w.val (A a i) ≤ 1) : w.val A.det ≤ 1 := by
  let B : Matrix n n w.val.valuationSubring :=
    of fun a i => ⟨A a i,h a i⟩
  have he : w.val.valuationSubring.subtype B.det = A.det :=
    w.val.valuationSubring.subtype.map_det B
  rw [← he]
  exact B.det.property

theorem kernel_integral (w : Place k M) (i j : Label)
    (v : Positions four → Label → M) (h : ∀ a l, w.val (v a l) ≤ 1) :
    w.val (kernelMinor M i j four v) ≤ 1 := by
  cases four
  · rw [kernel_pair]
    exact w.val.map_sub_le (val_mul_bound (h _ _) (h _ _)) (val_mul_bound (h _ _) (h _ _))
  rw [kernel_full]
  apply integral_det
  intro a l
  have hu (b : Label) : w.val (unitRow M b l) ≤ 1 := by
    unfold unitRow
    split <;> simp
  fin_cases a
  · exact (map_one w.val).le
  · exact hu i
  · exact hu j
  · exact h (0:Fin 4) l
  · exact h (1:Fin 4) l
  · exact h (2:Fin 4) l
  · exact h (3:Fin 4) l

theorem contraction_regular (h : ∀ i j, RegularForm d (W i j)) (four : Bool) :
    LocalBound d (contraction W four) := by
  intro w v hv
  rw [contraction_apply]
  apply w.val.map_sum_le
  intro i _
  apply w.val.map_sum_le
  intro j _
  rw [mul_comm]
  exact val_mul_bound (kernel_integral w i j v hv) (h i j w.val w.property)

theorem contraction_exact [CharP M 17] (h : ∀ i j, W i j ∈ Set.range d) (four : Bool) :
    Killed d (contraction W four) := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  choose x hx using h
  intro v
  refine ⟨∑ i, ∑ j, x i j * (kernelMinor M i j four v)^17,?_⟩
  rw [contraction_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [d.leibniz,derivative_power,smul_zero,zero_add,hx,smul_eq_mul,mul_comm]
  exact congrArg (W i j * ·) (kernel_natural (frobenius M 17) i j four v)

end Septic.HasseWitt
