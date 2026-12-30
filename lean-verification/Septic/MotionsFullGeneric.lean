import Septic.MotionsFullTransport

/-! Записка 61. §6. Доминантность на любой реализации независимых координат подстановки. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F k L M N : Type} [Field F] [Field k] [Field L] [Field M] [Field N]
    [Algebra F M] [Algebra F N] [Algebra F L] [Algebra L M] [Algebra L N]
    [IsScalarTower F L M] [IsScalarTower F L N] {n d : ℕ} {y : Fin n → M}

theorem independent_hom {z : Fin d → M} {w : Fin d → N}
    (hz : AlgebraicIndependent L z) (hw : AlgebraicIndependent L w) :
    ∃ f : adjoin L (Set.range z) →ₐ[L] N, ∀ (i : Fin d)
      (u : adjoin L (Set.range z)), u.val = z i → f u = w i := by
  let e := hz.aevalEquivField.symm.trans hw.aevalEquivField
  refine ⟨(adjoin L (Set.range w)).val.comp e.toAlgHom,fun i u hu => ?_⟩
  let p := MvPolynomial.X (R:=L) i
  let a := algebraMap (MvPolynomial (Fin d) L) (FractionRing (MvPolynomial (Fin d) L)) p
  have ha : hz.aevalEquivField a = u := Subtype.ext
    ((hz.aevalEquivField_algebraMap_apply_coe p).trans ((MvPolynomial.aeval_X _ _).trans hu.symm))
  have hb : (hw.aevalEquivField a).val = w i :=
    (hw.aevalEquivField_algebraMap_apply_coe p).trans (MvPolynomial.aeval_X _ _)
  change (e u).val = _
  rw [← ha,show e (hz.aevalEquivField a) = hw.aevalEquivField a by simp [e],hb]

theorem full_generic {z : Fin d → M} {w : Fin d → N}
    (hz : AlgebraicIndependent L z) (hw : AlgebraicIndependent L w) (x : Fin n → L)
    (h : FullImage F (combination (powerPlane d x) (Fin.cons 1 w))) :
    FullImage F (combination (powerPlane d x) (Fin.cons 1 z)) := by
  let D := adjoin L (Set.range z)
  let u (i : Fin d) : D := ⟨z i,subset_adjoin L _ (Set.mem_range_self i)⟩
  obtain ⟨f,hf⟩ := independent_hom hz hw
  have he : f ∘ u = w := funext fun i => hf i _ rfl
  rw [← he] at h
  exact (full_power_map (F:=F) D.val x u).mpr ((full_power_map f x u).mp h)

end Septic.Motions
