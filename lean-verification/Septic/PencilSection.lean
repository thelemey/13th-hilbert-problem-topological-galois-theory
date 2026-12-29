import Septic.PencilNorm

/-! Записка 49, §6. Сечение R(x)+vL(x) на модели v²=Q(x).
Проверяем степени и точное разложение нормы на линейный множитель
и исходную септику. -/
namespace Septic.Diagram.PencilNorm
open Polynomial
noncomputable section
variable {M : Type} [Field M] {a b c : M} {x t : Label → M}
    {U W : Form M} {z : Row M}

def evenPoly (A W : Form M) : M[X] :=
  evenPart (C (alpha A)) (C (beta A)) (columnPoly A 0) (columnPoly A 1)
    (columnPoly W 0) (columnPoly W 1) (columnPoly W 2)

def oddPoly (A W : Form M) : M[X] :=
  oddPart (C (alpha A)) (C (beta A)) (columnPoly W 0) (columnPoly W 1) (columnPoly W 2)

def coverPoly (Q : Quartic M) : M[X] :=
  C (Q 0)+C (Q 1)*X+C (Q 2)*X^2+C (Q 3)*X^3+C (Q 4)*X^4

def normPoly (A W : Form M) :=
  evenPoly A W ^ 2 - coverPoly (branchQuartic A) * oddPoly A W ^ 2

def scale (A U W : Form M) := 4*(alpha A + beta A^2)*baseResultant U W

theorem degrees (A W : Form M) :
    (evenPoly A W).natDegree ≤ 4 ∧ (oddPoly A W).natDegree ≤ 2 := by
  constructor
  · unfold evenPoly evenPart columnPoly
    compute_degree!
  · unfold oddPoly oddPart columnPoly
    compute_degree!

theorem even_eval (A W : Form M) (r : M) : (evenPoly A W).eval r = evenValue A W r := by
  simp [evenPoly,evenPart,evenValue,columnPoly,quad,transpose,specialize]

theorem odd_eval (A W : Form M) (r : M) : (oddPoly A W).eval r = oddValue A W r := by
  simp [oddPoly,oddPart,oddValue,columnPoly,quad,transpose,specialize]

theorem cover_eval (Q : Quartic M) (r : M) : (coverPoly Q).eval r = quarticAt Q r := by
  simp [coverPoly,quarticAt]

theorem member_eliminant (U W : Form M) (y r : M) :
    (eliminant (member U W y) W).eval r = (eliminant U W).eval r := by
  have he : specialize (member U W y) r = specialize U r + y • specialize W r := by
    funext j
    simp [specialize,quad,member,transpose]
    ring
  have hs (u w : Row M) : normal (u + y • w) w = normal u w := by
    funext i
    fin_cases i <;> simp [normal] <;> ring
  rw [eliminant_eval,eliminant_eval,he,hs]

theorem norm_factor [CharZero M] (h : RegularPencil x t U W z)
    (hx : RootLabels a b c x) (i : Fin 3) :
    let A := member U W (z i)
    scale A U W ≠ 0 ∧
    normPoly A W = C (scale A U W) * (X-C (residualX U W)) * septic a b c := by
  intro A
  refine ⟨mul_ne_zero (scalar_ne (h.diagram i)) h.resultant,?_⟩
  letI : Infinite M := Infinite.of_injective (fun n : ℕ => (n:M)) Nat.cast_injective
  apply Polynomial.funext
  intro r
  rw [normPoly,eval_sub,eval_pow,eval_mul,eval_pow,even_eval,odd_eval,cover_eval,
    norm (h.diagram i),member_eliminant,eliminant_factor hx h.left h.right]
  simp only [scale,eval_mul,eval_add,eval_sub,eval_C,eval_X,residualX]
  have hb := h.resultant
  field_simp
  ring

theorem section_zero (h : RegularPencil x t U W z) (hx : RootLabels a b c x) (i : Fin 3) :
    let A := member U W (z i)
    let f := fun r s => (evenPoly A W).eval r + alongT A r s*(oddPoly A W).eval r
    f (residualX U W) (residualY U W) = 0 ∧ ∀ m, f (x m) (t m) = 0 := by
  intro A f
  obtain ⟨hu,hw⟩ := residual_pair hx h.left h.right h.resultant h.minor
  simp only [f,even_eval,odd_eval]
  refine ⟨vanishes (h.diagram i) ?_ hw,
    fun m => vanishes (h.diagram i) ((h.diagram i).pairs m) (h.right.points m)⟩
  rw [atPair_member,hu,hw,mul_zero,add_zero]

end
end Septic.Diagram.PencilNorm
