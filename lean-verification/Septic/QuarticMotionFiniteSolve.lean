import Septic.QuarticMotionRegularMix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Записка 62. §7. Конечность скрытых параметров при невырожденной матрице в пределе. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
open IntermediateField
variable {x' y' : M} {F : IntermediateField k M}
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I M} {w h b : I → M}

omit [DecidableEq I] in
theorem matrix_mem {R : Subring M} (hA : ∀ i j, A i j ∈ R) (hw : ∀ i, w i ∈ R) (i : I) :
    A.mulVec w i ∈ R := R.sum_mem fun j _ => mul_mem (hA i j) (hw j)

theorem adjugate_finite (hA : ∀ i j, A i j ∈ V) (i j : I) : A.adjugate i j ∈ V := by
  let B : Matrix I I V := Matrix.of fun i j => ⟨A i j,hA i j⟩
  have he : V.subtype.mapMatrix B = A := by ext; rfl
  have ht := V.subtype.map_adjugate B
  rw [he] at ht
  rw [← ht]
  exact (B.adjugate i j).property

theorem solve_finite (hA : ∀ i j, A i j ∈ V) (hd : Reduces V A.det u) (hu : u ≠ 0)
    (hw : ∀ i, w i ∈ V) (hb : ∀ i, b i ∈ V) (he : w = A.mulVec h + b) (i : I) :
    h i ∈ V := by
  have hh (j : I) : A.mulVec h j ∈ V := by
    have hg := sub_mem (hw j) (hb j)
    rwa [he,Pi.add_apply,add_sub_cancel_right] at hg
  have ht : A.adjugate.mulVec (A.mulVec h) i ∈ V :=
    matrix_mem (R:=V.toSubring) (adjugate_finite hA) hh i
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at ht
  obtain ⟨t,ht',_⟩ := hd.inv hu
  have hi : A.det⁻¹ ∈ V := by rw [← ht'];exact t.property
  have hm := mul_mem hi ht
  change A.det⁻¹ * (A.det * h i) ∈ V at hm
  rwa [inv_mul_cancel_left₀ (hd.ne_zero hu)] at hm

end Septic.QuarticMotion
