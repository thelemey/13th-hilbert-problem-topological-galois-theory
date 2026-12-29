import Septic.HasseExteriorLattice
import Septic.NinetyDeterminant

/-! Записка 55. §4. При различных вычетах решётка равносильна целочисленности координат, в частности в постоянном базисе. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges
open Pic Ninety IntermediateField Polynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17] [IsAlgClosed k]
    (m : Cover k t z) {x : Exterior M four}

variable {u : Label → k}

omit [CharP k 17] [CharP M 17] [IsAlgClosed k] in
theorem delta_unit (hv : ∀ i, Value w (z i) (u i)) (hu : Function.Injective u) :
    w.val (delta z) = 1 := by
  have he : Value w (delta z) (delta u) := by
    apply Ninety.determinant_value
    intro i j
    rw [Matrix.vandermonde_apply,Matrix.vandermonde_apply]
    exact vpow (hv i) _
  apply le_antisymm (finite_value he)
  by_contra! h
  have h0 : Value w (delta z) 0 := by rwa [value_iff,map_zero,sub_zero]
  exact delta_ne_zero hu (Ninety.unique he h0)

omit [CharP k 17] [IsAlgClosed k] in
theorem residue_basis (hv : ∀ i, Value w (z i) (u i)) (hu : Function.Injective u)
    (x : Exterior M four) :
    IntegralAt w.val x ↔ ∀ I, w.val (coefficient z I x) ≤ 1 := by
  have hd := delta_unit hv hu
  have hi : Function.Injective z := by
    intro i j hij
    apply hu
    exact Ninety.unique ((congrArg (fun y => Value w y (u i)) hij).mp (hv i)) (hv j)
  exact integral_unit hi (fun i => finite_value (hv i)) hd x

omit [IsAlgClosed k] in
theorem standard_lattice (w : Place k M) (x : Exterior M four) :
    IntegralAt w.val x ↔ ∀ I, w.val (coefficient (labels M) I x) ≤ 1 := by
  apply residue_basis _ (labels_inj k)
  intro i
  simpa only [labels,map_natCast] using value_const w (labels k i)


end Wedges

end Septic.HasseWitt
