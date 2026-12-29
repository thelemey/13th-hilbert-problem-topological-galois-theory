import Mathlib.Algebra.Module.Submodule.Union
import Septic.NinetyBaseFree

/-! Записка 52. Выбор сечения над меньшим бесконечным полем с одновременным условием в конечном числе мест. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Layers l s} {U : Submodule F M}

def Reaches (B : Layers l s) (w : Place k M) (x : M) : Prop :=
  w.val x = WithZero.exp (B.coeff w.val)

theorem reaches_iff :
    Reaches B w x ↔ x ≠ 0 ∧ placeOrder w.val x + B.coeff w.val = 0 := by
  constructor
  · intro h
    refine ⟨fun he => WithZero.exp_ne_zero (h.symm.trans (by rw [he,map_zero])),?_⟩
    rw [placeOrder,h,WithZero.log_exp,neg_add_cancel]
  rintro ⟨hx,h⟩
  rw [placeOrder] at h
  have he : B.coeff w.val = WithZero.log (w.val x) := by omega
  rw [Reaches,he,WithZero.exp_log (val_ne_zero _ hx)]

structure Generates (B : Layers l s) (U : Submodule F M) : Prop where
  bounded : ∀ x ∈ U, x ∈ B.sections
  reaches : ∀ w : Place k M, ∃ x ∈ U, Reaches B w x

noncomputable def misses (B : Layers l s) (U : Submodule F M) (w : Place k M) : Submodule F U where
  carrier := {x | w.val x.val < WithZero.exp (B.coeff w.val)}
  zero_mem' := by
    change w.val 0 < _
    rw [map_zero]
    exact lt_of_le_of_ne zero_le' WithZero.exp_ne_zero.symm
  add_mem' := fun hx hy => w.val.map_add_lt hx hy
  smul_mem' a x hx := by
    change w.val (a • (x : M)) < _
    rw [Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply F k M]
    exact (mul_le_of_le_one_left zero_le' (w.property.2 _)).trans_lt hx

theorem Generates.avoid [Infinite F] (h : Generates B U) {ι : Type} [Finite ι]
    (q : ι → Place k M) : ∃ x ∈ U, ∀ i, Reaches B (q i) x := by
  have hn (i : ι) : misses B U (q i) ≠ ⊤ := by
    obtain ⟨x,hx,he⟩ := h.reaches (q i)
    intro ht
    have hh : (⟨x,hx⟩ : U) ∈ misses B U (q i) := by rw [ht]; trivial
    exact (ne_of_lt (show (q i).val x < WithZero.exp (B.coeff (q i).val) from hh)) he
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i => misses B U (q i)) hn
  exact ⟨x,x.property,fun i => le_antisymm (h.bounded x x.property (q i)) (le_of_not_gt (hx i))⟩

end Septic.Ninety
