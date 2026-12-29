import Septic.HasseCechComplex
import Septic.HasseTwistLattice

/-! Записка 55. §3. Пространства обычных и векторных коцепей Чеха на всём накрытии. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

def scalarSpace (k : Type) [Field k] [Algebra k M] (t : M) (P : ℤᵐ⁰ → Prop) :
    Submodule k M where
  carrier := {y | ∀ w : Place k M, P (w.val t) → w.val y ≤ 1}
  zero_mem' := fun w _ => by rw [map_zero];exact zero_le'
  add_mem' hx hy := fun w hw => w.val.map_add_le (hx w hw) (hy w hw)
  smul_mem' c x hx := fun w hw => by
    rw [Algebra.smul_def];exact val_mul_bound (w.property.2 c) (hx w hw)

def scalar (k : Type) [Field k] [Algebra k M] (t : M) : Charts k M where
  left := scalarSpace k t (· ≤ 1)
  right := scalarSpace k t (1 ≤ ·)
  overlap := scalarSpace k t (· = 1)
  left_le := fun _ h w hw => h w (le_of_eq hw)
  right_le := fun _ h w hw => h w (ge_of_eq hw)

noncomputable def tensorSpace (k : Type) [Field k] [Algebra k M] (t : M) (four : Bool)
    (P : ℤᵐ⁰ → Prop) : Submodule k (Exterior M four) where
  carrier := {y | ∀ I : Parts four, coefficient (Wedges.labels M) I y ∈ scalarSpace k t P}
  zero_mem' := fun I => by rw [LinearMap.map_zero];exact zero_mem _
  add_mem' hx hy := fun I => by rw [LinearMap.map_add];exact add_mem (hx I) (hy I)
  smul_mem' c x hx := fun I => by
    rw [← IsScalarTower.algebraMap_smul M,LinearMap.map_smul,IsScalarTower.algebraMap_smul M]
    exact (scalarSpace k t P).smul_mem _ (hx I)

theorem tensor_iff {P : ℤᵐ⁰ → Prop} :
    x ∈ tensorSpace k t four P ↔ ∀ w : Place k M, P (w.val t) → IntegralAt w.val x := by
  constructor
  · intro hx w hw
    exact (standard_lattice w x).mpr fun I => hx I w hw
  exact fun h I w hw => (standard_lattice w x).mp (h w hw) I

noncomputable def vectors (k : Type) [Field k] [Algebra k M] (t : M) (four : Bool) :
    Charts k (Exterior M four) where
  left := tensorSpace k t four (· ≤ 1)
  right := tensorSpace k t four (1 ≤ ·)
  overlap := tensorSpace k t four (· = 1)
  left_le := fun _ h I => (scalar k t).left_le (h I)
  right_le := fun _ h I => (scalar k t).right_le (h I)

theorem on_overlap_vectors :
    OnOverlap σ x ↔ Symmetric σ x ∧ x ∈ (vectors k t four).overlap :=
  and_congr_right (fun _ => (tensor_iff (k:=k) (t:=t) (P:=(· = 1)) (x:=x)).symm)

theorem on_left_vectors :
    OnLeft σ x ↔ Symmetric σ x ∧ x ∈ (vectors k t four).left :=
  and_congr_right (fun _ => (tensor_iff (k:=k) (t:=t) (P:=(· ≤ 1)) (x:=x)).symm)

theorem on_right_vectors :
    OnRight σ x ↔ Symmetric σ x ∧ x ∈ (vectors k t four).right :=
  and_congr_right (fun _ => (tensor_iff (k:=k) (t:=t) (P:=(1 ≤ ·)) (x:=x)).symm)


end Cech

end Septic.HasseWitt
