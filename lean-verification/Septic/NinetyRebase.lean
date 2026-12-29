import Septic.NinetyMinimal
import Septic.NinetyUniform

/-! Записка 52. Нормировка столбцов степенями параметра над бесконечностью. -/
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
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)

noncomputable def rebase (s : M) (d : ι → ℤ) (A : Matrix ι ι M) : Matrix ι ι M :=
  of fun i j => s^(-d j)*A i j

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem Frame.rebased_member (F : Frame B V d A) (j : ι) :
    (rebase s d A).col j ∈ V := by
  let t : k⟮s⟯ := ⟨_,k⟮s⟯.pow_mem (mem_adjoin_simple_self k s) (-d j)⟩
  exact V.smul_mem t (F.member j)

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem Frame.rebased_det (F : Frame B V d A) (hn : s ≠ 0) : (rebase s d A).det ≠ 0 := by
  rw [rebase,det_mul_row]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ hn) F.independent

include m₀

theorem Frame.rebased_bound (F : Frame B V d A) (hw : 1 < w.val s) (j : ι) :
    BoundedAt w 5 ((rebase s d A).col j) := by
  intro i
  have hh := AtLeast.exact_order w (s^(-d j))
  rw [order_zpow,m₀.order_seven hw] at hh
  exact (hh.mul ((F.bounds j).2 w hw i)).weaken (by omega)

theorem Frame.rebased_order (F : Frame B V d A) (hw : 1 < w.val s) :
    placeOrder w.val (rebase s d A).det =
      7 * (∑ i, d i) + placeOrder w.val A.det := by
  have hn : s ≠ 0 := fun he => m₀.trans (he.symm ▸ isAlgebraic_zero)
  have he (i : ι) (_ : i ∈ univ) : s^(-d i) ≠ 0 := zpow_ne_zero _ hn
  rw [rebase,det_mul_row,order_mul _ (prod_ne_zero_iff.mpr he) F.independent,
    order_product _ _ he,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [order_zpow,m₀.order_seven hw]
  ring

end Septic.Ninety
