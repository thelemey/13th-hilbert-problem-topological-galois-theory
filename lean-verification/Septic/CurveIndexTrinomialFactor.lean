import Septic.CurveIndexTrinomialLift
import Septic.CurveIndexPencilConstruct

/-! Записка 04. §§4, 7. Восстановление упорядоченных корней трёхчлена из модели пучка. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M]
open Equiv MulAction Ninety
variable {z : Label → M} {u v : M}

noncomputable def threeTerm (j : ℕ) (u v : M) : M[X] :=
  X^7 + C u * X^j + C v

theorem three_root : (threeTerm j u v).IsRoot x ↔ TrinomialRoot j u v x := by
  simp [IsRoot,threeTerm,TrinomialRoot]

theorem three_coeff (j : ℕ) (u v : M) (d : ℕ) :
    (threeTerm j u v).coeff d =
      (if d = 7 then 1 else 0) + (if d = j then u else 0) + if d = 0 then v else 0 := by
  simp [threeTerm,coeff_X_pow,coeff_C_mul,coeff_C,eq_comm]

theorem three_factor (hj : j < 7) (hi : Function.Injective z)
    (hz : ∀ i, TrinomialRoot j u v (z i)) :
    sevenPolynomial z = threeTerm j u v := by
  apply sub_eq_zero.mp
  apply vanishes_at_seven hi
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub,three_coeff,if_neg (by omega : n ≠ j),if_neg (by omega : n ≠ 0),
      add_zero,add_zero]
    split
    · next he => rw [he,seven_leading,sub_self]
    next he => rw [coeff_eq_zero_of_natDegree_lt (by rw [seven_degree]; omega),sub_zero]
  intro i
  have he : aeval (z i) (threeTerm j u v) = 0 := three_root.mpr (hz i)
  rw [map_sub,he,sub_zero,sevenPolynomial,pointsPolynomial,map_prod]
  exact prod_eq_zero (mem_univ i) (by rw [map_sub,aeval_X,aeval_C];simp)

def lifted (j : ℕ) (z : Label → M) := fun i => liftMark j (z i)

variable (m : PencilModel k j s z)
include m

theorem PencilModel.ne : s ≠ 0 := fun he => m.trans (he.symm ▸ isAlgebraic_zero)

theorem PencilModel.mark (i : Label) :
    mark j (liftU j s) (liftV j s) (lifted j z i) = z i :=
  (pencil_at m.roots i).lift_inverse m.shape m.ne

theorem PencilModel.lift_injective [CharZero M] : Function.Injective (lifted j z) := by
  intro a b he
  apply m.inj
  rw [← m.mark a,← m.mark b,he]

theorem PencilModel.lift_eq [CharZero M] :
    sevenPolynomial (lifted j z) = threeTerm j (liftU j s) (liftV j s) :=
  three_factor (by rcases m.shape with rfl|rfl <;> decide) m.lift_injective
    (fun i => (pencil_at m.roots i).lift_root m.shape m.ne)

end Septic.CurveIndex
