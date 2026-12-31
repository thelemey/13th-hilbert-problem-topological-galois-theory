import Septic.CurveIndexLinearBlock

/-! Записка 04. §7, лемма 4. Уравнения в координатах базы и точки аффинного конуса. -/
namespace Septic.CurveIndex
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {r : ℕ} {W : Matrix I I k} {q : Fin r → k} {x : I → M}
    {A : Fin r × (Option I ⊕ Fin r) → M}

noncomputable def cutForms (W : Matrix I I k) (q : Fin r → k) :
    Option I ⊕ Fin r → MvPolynomial I k
  | .inl none => 1
  | .inl (some i) => ∑ j, C (W i j)*X j
  | .inr i => C (q i)

omit [DecidableEq I] in
theorem cut_eval (W : Matrix I I k) (q : Fin r → k) (x : I → M) (i : I) :
    aeval x (cutForms W q (.inl (some i))) = (changeMatrix M W *ᵥ x) i := by
  simp [cutForms,changeMatrix,mulVec,dotProduct]

omit [DecidableEq I] in
theorem cut_expand (A : Fin r × (Option I ⊕ Fin r) → M) (W : Matrix I I k)
    (q : Fin r → k) (x : I → M) (i : Fin r) :
    let b := cutCoefficients A (changeMatrix M W) (algebraMap k M ∘ q)
    (∑ l, A (i,l)*aeval x (cutForms W q l)) = b (i,none) + ∑ j, b (i,some j)*x j := by
  intro b
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  simp only [cut_eval,show cutForms W q (.inl none) = 1 from rfl,map_one,mul_one,
    show ∀ l, cutForms W q (.inr l) = C (q l) from fun _ => rfl,aeval_C]
  have he : (∑ l, A (i,.inl (some l)) * (changeMatrix M W *ᵥ x) l) =
      ∑ j, b (i,some j)*x j :=
    congrFun (Matrix.mulVec_mulVec x (cutBlock A) (changeMatrix M W)) i
  rw [he,add_right_comm]
  rfl

end Septic.CurveIndex
