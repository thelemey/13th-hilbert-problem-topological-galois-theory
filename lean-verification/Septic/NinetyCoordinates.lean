import Septic.NinetyDeterminant

/-! Записка 52. Постоянные замены координат в фильтрации и линейные комбинации столбцов. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}

def BoundedAt (w : Place k M) (n : ℤ) (u : ι → M) : Prop :=
  ∀ i, AtLeast w n (u i)

noncomputable def liftMatrix (M : Type) [Field M] [Algebra k M] (C : Matrix ι ι k) :
    Matrix ι ι M := (algebraMap k M).mapMatrix C

noncomputable def liftVec (M : Type) [Field M] [Algebra k M] (c : ι → k) : ι → M :=
  fun i => algebraMap k M (c i)

theorem lift_det (M : Type) [Field M] [Algebra k M] (C : Matrix ι ι k) :
    (liftMatrix M C).det = algebraMap k M C.det :=
  ((algebraMap k M).map_det C).symm

theorem BoundedAt.change (hu : BoundedAt w n u) (C : Matrix ι ι k) :
    BoundedAt w n (liftMatrix M C *ᵥ u) := fun _ =>
  AtLeast.sum univ fun i _ => (hu i).mul_const _

theorem bounded_change (hc : C.det ≠ 0) :
    BoundedAt w n (liftMatrix M C *ᵥ u) ↔ BoundedAt w n u := by
  refine ⟨fun h => ?_,fun h => h.change C⟩
  have hh := h.change C⁻¹
  rw [mulVec_mulVec,liftMatrix,liftMatrix,← map_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),map_one,one_mulVec] at hh
  exact hh

theorem changed_order (w : Place k M) (hc : C.det ≠ 0) (ha : A.det ≠ 0) :
    placeOrder w.val (liftMatrix M C * A).det = placeOrder w.val A.det := by
  rw [det_mul,lift_det,order_mul _ ((_root_.map_ne_zero _).mpr hc) ha,
    w.property.constant_order,zero_add]

omit [DecidableEq ι] in
theorem column_sum (h : ∀ i, A.col i ∈ V) (c : ι → k) : A *ᵥ liftVec M c ∈ V := by
  let f (i : ι) := (algebraMap k k⟮s⟯ (c i)) • A.col i
  have he : A *ᵥ liftVec M c = ∑ i, f i := by
    funext j
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    change A j i * algebraMap k M (c i) = algebraMap k k⟮s⟯ (c i) • A j i
    rw [Algebra.smul_def,mul_comm]
    rfl
  rw [he]
  exact V.sum_mem fun i _ => V.smul_mem _ (h i)

end Septic.Ninety
