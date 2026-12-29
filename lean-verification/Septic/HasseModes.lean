import Septic.HasseEnumeration
import Septic.HasseCoefficient
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Записка 55. §5. Формула (5) на индексах (I,l), без обращения к двоичным данным. -/
namespace Septic.HasseWitt
open Finset Polynomial
variable {n : ℕ} {four : Bool} {data offset sets lookup : ℕ}

abbrev Parts (four : Bool) := ↥((Icc 1 6 : Finset ℕ).powersetCard (exteriorSize four))

def part (I : Parts four) := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2

def partWeight (I : Parts four) := ∑ i ∈ I.val, i

abbrev Mode (four : Bool) := Σ I : Parts four, ↥(Ico 1 (partWeight I))

def toMode (four : Bool) : ↥(basisSet four) ≃ Mode four where
  toFun x := ⟨⟨x.val.1,(mem_sigma.mp x.property).1⟩,x.val.2,(mem_sigma.mp x.property).2⟩
  invFun x := ⟨⟨x.1.val,x.2.val⟩,mem_sigma.mpr ⟨x.1.property,x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def wedgeMatrix {R : Type} [CommRing R] (t : R) (J I : Parts four) :
    Matrix (Fin (exteriorSize four)) (Fin (exteriorSize four)) R :=
  Matrix.of fun j i => entry t (part J j) (part I i)

noncomputable def HW (k : Type) [Field k] (four : Bool) : Matrix (Mode four) (Mode four) k :=
  Matrix.of fun j i => if j.2.val ≤ 17*i.2.val then
    (wedgeMatrix (X:k[X]) j.1 i.1).det.coeff (17*i.2.val-j.2.val) else 0

noncomputable def orderModes (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (hn : n = if four then 195 else 90) :
    Fin n ≃ Mode four := (enumerate h hs hn).trans (toMode four)

theorem part_order (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (hn : n = if four then 195 else 90)
    (i : Fin n) (a : Fin (exteriorSize four)) :
    part (orderModes h hs hn i).1 a = slot (subsetCode (codeAt data i.val)) a.val :=
  congrFun (column_order h hs i).symm a

theorem reindexed (k : Type) [Field k] (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (hn : n = if four then 195 else 90) :
    (HW k four).submatrix (orderModes h hs hn) (orderModes h hs hn) = hasse k four data n := by
  ext i j
  simp only [Matrix.submatrix_apply,HW,Matrix.of_apply,wedgeMatrix,part_order,hasse]
  rfl

theorem hw_values (k : Type) [Field k] (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (hn : n = if four then 195 else 90) :
    (HW k four).det = (hasse k four data n).det ∧
    (HW k four).trace = (hasse k four data n).trace := by
  rw [← reindexed k h hs hn]
  exact ⟨(Matrix.det_submatrix_equiv_self _ _).symm,
    (Equiv.sum_comp (orderModes h hs hn) (fun i => HW k four i i)).symm⟩

end Septic.HasseWitt
