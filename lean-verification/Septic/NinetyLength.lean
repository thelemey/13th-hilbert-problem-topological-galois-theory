import Septic.NinetyWeights

/-! Записка 52. Локальная формула длины через порядок определителя матрицы сечений. -/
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

def Saturated (w : Place k M) (n e : ℤ) (A : Matrix ι ι M) : Prop :=
  ∀ c : ι → k, BoundedAt w (n+e) (A *ᵥ liftVec M c) → c = 0

omit [DecidableEq ι] in
theorem bounded_combination (hb : ∀ j, BoundedAt w n (A.col j)) (c : ι → k) :
    BoundedAt w n (A *ᵥ liftVec M c) := by
  intro i
  apply AtLeast.sum
  intro j _
  change AtLeast w n (A i j * algebraMap k M (c j))
  rw [mul_comm]
  exact (hb j i).mul_const _

theorem WeightChart.determinant [IsAlgClosed k] (P : WeightChart w V e) (h : CurveField k M)
    (ha : A.det ≠ 0) (hv : ∀ j, A.col j ∈ V) (hb : ∀ j, BoundedAt w n (A.col j))
    (hs : Saturated w n e A) :
    placeOrder w.val A.det = (Fintype.card ι : ℤ)*n + P.length (-n) := by
  let L := liftMatrix M P.matrix
  let r (i : ι) := n + ((-n-P.weight i)%e)
  have hl : (L*A).det ≠ 0 := by
    unfold L
    rw [det_mul,lift_det]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr P.invertible) ha
  have hh (i j : ι) : AtLeast w (r i) ((L*A) i j) :=
    P.lower (hv j) (hb j) i
  have ht (c : ι → k) (hc : ∀ i, AtLeast w (r i + 1)
      (∑ j, (L*A) i j * algebraMap k M (c j))) : c = 0 := by
    apply hs
    apply P.next_bound (column_sum hv c) (bounded_combination hb c)
    intro i
    rw [mulVec_mulVec]
    exact hc i
  rw [← changed_order w P.invertible ha,saturated_det h hl hh ht]
  simp only [r,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,length]

end Septic.Ninety
