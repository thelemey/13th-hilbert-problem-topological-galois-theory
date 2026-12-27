import Septic.RootMotion

/-! Записка 44, §9. Универсальное свойство поля одного рационального
параметра с заданным значением образа. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {E M K : Type} [Field E] [Field M] [Field K] [Algebra E M] [Algebra E K]
    {t : M} {r : K}

theorem rational_parameter (ht : Transcendental E t) (hm : E⟮t⟯ = ⊤)
    (hr : Transcendental E r) : ∃ f : M →ₐ[E] K, f t = r := by
  let X := adjoin E (Set.range ![t])
  let Y := adjoin E (Set.range ![r])
  have hi := algebraicIndependent_iff_transcendental.mpr ht
  have hj := algebraicIndependent_iff_transcendental.mpr hr
  have hx : X = ⊤ := by
    have hh : Set.range ![t] = {t} := by ext a; simp [eq_comm]
    unfold X
    rwa [hh]
  let q := MvPolynomial.X (R := E) (0 : Fin 1)
  let p := algebraMap (MvPolynomial (Fin 1) E) (FractionRing (MvPolynomial (Fin 1) E)) q
  let e := hi.aevalEquivField.symm.trans hj.aevalEquivField
  let b := AlgEquiv.ofBijective X.val ⟨X.val.injective,fun a =>
    ⟨⟨a,by rw [hx];trivial⟩,rfl⟩⟩
  have hu : b (hi.aevalEquivField p) = t :=
    (hi.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _)
  have hv : Y.val (hj.aevalEquivField p) = r :=
    (hj.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _)
  refine ⟨Y.val.comp (e.toAlgHom.comp b.symm.toAlgHom),?_⟩
  change Y.val (e (b.symm t)) = r
  have hb : b.symm t = hi.aevalEquivField p :=
    (congrArg b.symm hu.symm).trans (b.symm_apply_apply _)
  have he : e (hi.aevalEquivField p) = hj.aevalEquivField p := by simp [e]
  exact (congrArg (fun z => Y.val (e z)) hb).trans ((congrArg Y.val he).trans hv)

end Septic
