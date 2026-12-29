import Septic.NinetyRebase
import Septic.NinetyFiniteStep

/-! Записка 52. Независимость приведённых столбцов в слое над бесконечностью. -/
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

omit [CharZero k] [CharZero M] [IsAlgClosed k] [DecidableEq ι] in
theorem rebase_mul (hs : s ≠ 0) (A : Matrix ι ι M) (d : ι → ℤ) (c : ι → M) (j : ι) :
    A *ᵥ (fun i => s^(d j-d i)*c i) = s^(d j) • (rebase s d A *ᵥ c) := by
  ext i
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,rebase,of_apply]
  apply sum_congr rfl
  intro r _
  rw [sub_eq_add_neg,zpow_add₀ hs]
  ring

include m₀

theorem Minimal.at_infinity (F : Minimal B V d A) (hu : Uniform V) (hw : 1 < w.val s) :
    Saturated w 5 7 (rebase s d A) := by
  intro c hc
  by_contra hn
  obtain ⟨j,hj,hmax⟩ := highest hn d
  have hs : s ≠ 0 := fun he => m₀.trans (he.symm ▸ isAlgebraic_zero)
  let t (i : ι) := s^(d j-d i)*liftVec M c i
  have hy := column_sum F.1.rebased_member c
  apply F.no_replace (j:=j) (c:=t)
  · intro i
    exact k⟮s⟯.mul_mem (k⟮s⟯.pow_mem (mem_adjoin_simple_self k s) _)
      (k⟮s⟯.algebraMap_mem _)
  · exact mul_ne_zero (zpow_ne_zero _ hs) ((_root_.map_ne_zero _).mpr hj)
  constructor
  · intro p hp i
    apply AtLeast.sum
    intro r _
    change AtLeast p _ (A i r * (s^(d j-d r)*algebraMap k M (c r)))
    by_cases hr : c r = 0
    · rw [hr,map_zero,mul_zero,mul_zero]
      exact AtLeast.zero _ _
    have ht := AtLeast.exact_order p (s^(d j-d r))
    rw [order_zpow] at ht
    have hh := ht.weaken (mul_nonneg (sub_nonneg.mpr (hmax _ hr)) (order_nonneg p.val hp))
    rw [mul_comm (s^_)]
    exact ((F.1.bounds r).1 p hp i |>.mul (hh.mul_const _)).weaken (by omega)
  intro p hp i
  unfold t
  rw [rebase_mul hs]
  have ht := AtLeast.exact_order p (s^d j)
  rw [order_zpow,m₀.order_seven hp] at ht
  have hh := hu.infinity m₀ hy hw hc hp i
  exact (ht.mul hh).weaken (by omega)

end Septic.Ninety
