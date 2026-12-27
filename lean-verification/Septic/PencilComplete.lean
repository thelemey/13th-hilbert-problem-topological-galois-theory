import Septic.DiagramParameters

/-! Записка 47. Любая ненулевая вырожденная матрица через
семь пар пропорциональна ровно одной из трёх найденных матриц.
Направление на бесконечности учтено отдельно. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {x t : Label → M} {D : IntermediateField k M} {A U W : Form M} {z : Row M}

def Scaled (A B : Form M) : Prop := ∃ a : M, a ≠ 0 ∧ ∀ i j, A i j = a*B i j

theorem atPair_linear (U W : Form M) (a b x t : M) :
    atPair (fun i j => a*U i j+b*W i j) x t = a*atPair U x t+b*atPair W x t := by
  simp [atPair,quad,specialize,transpose]
  ring

theorem RegularPencil.span (h : RegularPencil x t U W z)
    (ha : ∀ i, atPair A (x i) (t i) = 0) :
    ∀ i j, A i j = A 2 1*U i j + A 2 2*W i j := by
  let B (i j) := A 2 1*U i j + A 2 2*W i j
  have hb : Fits x t (A 2 1) (A 2 2) B := by
    refine ⟨by simp [B,h.left.first,h.right.first],by simp [B,h.left.second,h.right.second],?_⟩
    intro i
    unfold B
    rw [atPair_linear,h.left.points,h.right.points,mul_zero,mul_zero,add_zero]
  have hs : Fits x t (A 2 1) (A 2 2) A := ⟨rfl,rfl,ha⟩
  exact fun i j => congrFun (congrFun (hs.unique hb (isUnit_iff_ne_zero.mpr h.rank)) i) j

theorem determinant_scale (A : Form M) (a : M) :
    determinant (fun i j => a*A i j) = a^3 * determinant A := by
  simp [determinant,normal]
  ring

theorem RegularPencil.complete (h : RegularPencil x t U W z) (hne : A ≠ 0)
    (hs : determinant A = 0) (ha : ∀ i, atPair A (x i) (t i) = 0) :
    ∃! i, Scaled A (member U W (z i)) := by
  have he := h.span ha
  have hn : A 2 1 ≠ 0 := by
    intro hz
    have hu : A = fun i j => A 2 2*W i j := by
      funext i j
      simpa only [hz,zero_mul,zero_add] using he i j
    have hd : (A 2 2)^3 * determinant W = 0 :=
      (determinant_scale W _).symm.trans ((congrArg determinant hu).symm.trans hs)
    have hh := (mul_eq_zero.mp hd).resolve_right h.lead
    have hb : A 2 2 = 0 := by simpa using hh
    exact hne (hu.trans (by simp [hb]; rfl))
  let r := A 2 2 / A 2 1
  have hu : A = fun i j => A 2 1 * member U W r i j := by
    funext i j
    rw [he i j,member,mul_add,← mul_assoc,show A 2 1 * r = A 2 2 from mul_div_cancel₀ _ hn]
  have hd : determinant (member U W r) = 0 := by
    have hh := (congrArg determinant hu).symm.trans hs
    rw [determinant_scale] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hn)
  obtain ⟨i,hi⟩ := (h.branches r).mp hd
  refine ⟨i,⟨A 2 1,hn,?_⟩,?_⟩
  · intro j l
    rw [hi]
    exact congrFun (congrFun hu j) l
  · rintro l ⟨a,ha,hA⟩
    have ha' : A 2 1 = a := by simpa [member,h.left.first,h.right.first] using hA 2 1
    have hb : A 2 2 = a*z l := by simpa [member,h.left.second,h.right.second] using hA 2 2
    apply h.distinct
    rw [hi,show r = A 2 2 / A 2 1 from rfl,ha',hb,mul_div_cancel_left₀ _ ha]

end Septic.Diagram
