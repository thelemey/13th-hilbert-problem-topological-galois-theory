import Septic.CurveIndexStarPoint
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 04. §7. Точки с симметрией правильных семиугольника и шестиугольника. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

theorem polygon_sum {n d : ℕ} (ht : IsPrimitiveRoot t n) (hd : d ≠ 0) (hl : d < n) :
    ∑ i : Fin n, (t ^ i.val)^d = 0 := by
  have he (i : Fin n) : (t ^ i.val)^d = (t^d)^i.val := by rw [← pow_mul,mul_comm,pow_mul]
  rw [sum_congr rfl (fun i _ => he i),Fin.sum_univ_eq_sum_range (fun j => (t^d)^j)]
  apply (mul_eq_zero.mp (show (∑ i ∈ range n, (t^d)^i) * (t^d-1) = 0 by
    rw [geom_sum_mul,← pow_mul,mul_comm,pow_mul,ht.pow_eq_one,one_pow,sub_self])).resolve_right
  exact sub_ne_zero.mpr (ht.pow_ne_one_of_pos_of_lt hd hl)

variable (k) [CharZero k] [IsAlgClosed k]

theorem heptagon : ∃ x : Label → k, Star x ∧ ∑ i, x i ^ 6 = 0 := by
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 7
  refine ⟨fun i => a^i.val,⟨fun j => polygon_sum ha (Nat.succ_ne_zero j.val) (by omega),
    0,by simp⟩,polygon_sum ha (by decide : 6 ≠ 0) (by decide)⟩

theorem hexagon : ∃ x : Label → k, Star x ∧ ∃ i, x i = 0 := by
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 6
  let u := fun i : Fin 6 => a^i.val
  let y : Label → k := Fin.cons 0 u
  refine ⟨y,⟨?_,(0 : Fin 6).succ,by simp [y,u]⟩,0,rfl⟩
  intro j
  rw [Fin.sum_univ_succ]
  simp only [y,Fin.cons_zero,Fin.cons_succ,zero_pow (Nat.succ_ne_zero j.val),zero_add]
  exact polygon_sum ha (Nat.succ_ne_zero j.val) (by omega)

end Septic.CurveIndex
