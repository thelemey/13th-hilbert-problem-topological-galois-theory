import Septic.MotionsFreeCoordinate

/-! Записка 61. §6. Специализация нескольких параметров в полиномиальном семействе без знаменателей. -/
namespace Septic.Motions
open MvPolynomial Finset IntermediateField
open scoped Classical
variable {F E M I J : Type} [Field F] [Field E] [Field M] [Algebra F E]
    [Algebra E M] [Algebra F M] [IsScalarTower F E M] {t : I → M}

noncomputable def parameterValues (s : Finset I) (Y : J → MvPolynomial I E)
    (t : I → M) : J ⊕ I → M :=
  Sum.elim (fun j => aeval (fun i => if i ∈ s then t i else 0) (Y j)) t

noncomputable def parameterForms (s : Finset I) (Y : J → MvPolynomial I E) :
    J ⊕ I → MvPolynomial I E :=
  Sum.elim (fun j => aeval (fun i => if i ∈ s then X i else 0) (Y j)) X

theorem evaluate_parameters (s : Finset I) (Y : J → MvPolynomial I E)
    (t : I → M) (P : MvPolynomial (J ⊕ I) F) :
    aeval t (aeval (parameterForms s Y) P) = aeval (parameterValues s Y t) P := by
  let f := (aeval (R:=E) t).restrictScalars F
  have he : (fun l => f (parameterForms s Y l)) = parameterValues s Y t := by
    funext l
    cases l with
    | inr i => exact aeval_X _ _
    | inl j =>
      change aeval t (aeval (fun i => if i ∈ s then X i else 0) (Y j)) = _
      rw [comp_aeval_apply]
      simp only [apply_ite,aeval_X,map_zero,parameterValues,Sum.elim_inl]
  exact (comp_aeval_apply _ f P).trans (by rw [he])

theorem eval_drop {y y' : J → M} {j : J} (P : MvPolynomial J F)
    (h : y' j = 0) (he : ∀ l, l ≠ j → y l = y' l) :
    aeval y (dropCoordinate j P) = aeval y' P := by
  have hh : (aeval y).comp (dropCoordinate (F:=F) j) = aeval (R:=F) y' := by
    ext l
    by_cases hn : l = j
    · simp [hn,dropCoordinate,h]
    simp [hn,dropCoordinate,he l hn]
  exact DFunLike.congr_fun hh P

theorem delete_parameter (s : Finset I) {i : I} (hi : i ∉ s) (Y : J → MvPolynomial I E)
    (P : MvPolynomial (J ⊕ I) F) (ht : AlgebraicIndependent E t)
    (hp : aeval (parameterValues (insert i s) Y t) P = 0) :
    aeval (parameterValues s Y t) (dropCoordinate (Sum.inr i) P) = 0 := by
  let u (q : I) := if q = i then 0 else t q
  rw [← evaluate_parameters] at hp
  have hh := ht.eq_zero_of_aeval_eq_zero _ hp
  have hu : aeval (parameterValues (insert i s) Y u) P = 0 := by
    rw [← evaluate_parameters,hh,map_zero]
  refine (eval_drop P ?_ ?_).trans hu
  · simp [parameterValues,u]
  rintro (j|q) hq
  · have hz : (fun q => if q ∈ insert i s then u q else 0) =
        fun q => if q ∈ s then t q else 0 := by
      funext q;by_cases h : q = i <;> simp [u,h,hi]
    simp only [parameterValues,Sum.elim_inl,hz]
  have h : q ≠ i := fun e => hq (congrArg Sum.inr e)
  simp [u,parameterValues,h]

end Septic.Motions
