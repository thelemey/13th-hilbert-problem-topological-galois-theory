import Septic.RationalParameter

/-! Записка 59. §5. Отождествление поля сечения с рациональным подполем констант. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {F M k : Type} [Field F] [Field M] [Field k]
    [Algebra F M] [Algebra F k] {u h : M} {a b : k}

theorem pair_field (x y : M) : adjoin F (Set.range ![y,x]) = F⟮x,y⟯ := by
  congr 1
  ext z
  simp [eq_comm,or_comm]

theorem pair_map (hi : AlgebraicIndependent F ![h,u])
    (hj : AlgebraicIndependent F ![b,a]) :
    ∃ e : F⟮u,h⟯ ≃ₐ[F] F⟮a,b⟯,
      (e ⟨u,mem_adjoin_pair_left F u h⟩).val = a ∧
      (e ⟨h,mem_adjoin_pair_right F u h⟩).val = b := by
  let A := MvPolynomial (Fin 2) F
  let q (j : Fin 2) := algebraMap A (FractionRing A) (MvPolynomial.X j)
  let v := hi.aevalEquivField.trans (equivOfEq (pair_field u h))
  let w := hj.aevalEquivField.trans (equivOfEq (pair_field a b))
  have hv (i : Fin 2) : (v (q i)).val = ![h,u] i :=
    (hi.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)
  have hw (i : Fin 2) : (w (q i)).val = ![b,a] i :=
    (hj.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)
  refine ⟨v.symm.trans w,?_,?_⟩
  · have hh : v (q 1) = ⟨u,mem_adjoin_pair_left F u h⟩ := Subtype.ext (hv 1)
    rw [← hh,AlgEquiv.trans_apply,v.symm_apply_apply]
    exact hw 1
  have hh : v (q 0) = ⟨h,mem_adjoin_pair_right F u h⟩ := Subtype.ext (hv 0)
  rw [← hh,AlgEquiv.trans_apply,v.symm_apply_apply]
  exact hw 0

end Septic.Places
