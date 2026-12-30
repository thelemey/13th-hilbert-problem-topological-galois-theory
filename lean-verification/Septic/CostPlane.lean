import Septic.CostFree

/-! Записка 60. §4. Произвольная линейная параметризация сечения и её специальный слой. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}

noncomputable def plane (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) (i : Fin n) :=
  ∑ l, A (i,l) * t l

def PlaneSol (A : Fin n × Fin (m+1) → M) (t : Fin (m+1) → M) : Prop :=
  t 0 = 1 ∧ Moments m (plane A t)

abbrev PlanePoints (A : Fin n × Fin (m+1) → M) :=
  {t : Fin (m+1) → M // PlaneSol A t}

def pivot (e : Fin m ⊕ Fin r ≃ Fin n) (i : Fin n) : Fin (m+1) :=
  Sum.elim Fin.succ (fun _ => 0) (e.symm i)

noncomputable def specialPlane (M : Type) [Field M] (e : Fin m ⊕ Fin r ≃ Fin n)
    (p : Fin n × Fin (m+1)) : M := if pivot e p.1 = p.2 then 1 else 0

theorem special_plane (e : Fin m ⊕ Fin r ≃ Fin n) (t : Fin (m+1) → M) (i) :
    plane (specialPlane M e) t i = t (pivot e i) := by
  simp [plane,specialPlane,ite_mul]

theorem pivot_sum (e : Fin m ⊕ Fin r ≃ Fin n) (f : Fin (m+1) → M) :
    ∑ i, f (pivot e i) = (∑ j : Fin m, f j.succ) + r * f 0 := by
  rw [← e.sum_comp (fun i => f (pivot e i)),Fintype.sum_sum_type]
  simp [pivot,nsmul_eq_mul]

theorem PlaneSol.special (h : PlaneSol (specialPlane M e) t) :
    Special r (fun i => t i.succ) := by
  intro j
  have he := h.2 j
  simp only [special_plane] at he
  rw [pivot_sum e (fun l => t l ^ (j.val+1)),h.1,one_pow,mul_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem plane_affine [CharZero M] (ht : t ≠ 0) (h : Moments m (plane (specialPlane M e) t)) :
    t 0 ≠ 0 := by
  intro hz
  have hh : Moments m (fun i : Fin m => t i.succ) := by
    intro j
    have he := h j
    simp only [special_plane] at he
    rwa [pivot_sum e (fun l => t l ^ (j.val+1)),hz,zero_pow (Nat.succ_ne_zero _),
      mul_zero,add_zero] at he
  apply ht
  funext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact hh.all_zero i

end Septic.Cost
