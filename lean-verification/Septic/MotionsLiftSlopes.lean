import Septic.MotionsSecantSlopes

/-! Записка 61. §6. Два продолжения с одинаковыми наклонами в поле секущих. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M]
    {t : I → M} {f : I → E} {g : E}

omit [Finite I] in
theorem rational_tuple [Algebra E K] {r : I → K} (ht : AlgebraicIndependent E t)
    (hm : adjoin E (Set.range t) = ⊤)
    (hr : AlgebraicIndependent E r) : ∃ f : M →ₐ[E] K, ∀ i, f (t i) = r i := by
  let X := adjoin E (Set.range t)
  let Y := adjoin E (Set.range r)
  let e := ht.aevalEquivField.symm.trans hr.aevalEquivField
  let b := AlgEquiv.ofBijective X.val ⟨X.val.injective,fun a =>
    ⟨⟨a,by rw [show X = ⊤ from hm];trivial⟩,rfl⟩⟩
  refine ⟨Y.val.comp (e.toAlgHom.comp b.symm.toAlgHom),fun i => ?_⟩
  let q := MvPolynomial.X (R:=E) i
  let p := algebraMap (MvPolynomial I E) (FractionRing (MvPolynomial I E)) q
  have hu : b (ht.aevalEquivField p) = t i :=
    (ht.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _)
  have hv : Y.val (hr.aevalEquivField p) = r i :=
    (hr.aevalEquivField_algebraMap_apply_coe q).trans (MvPolynomial.aeval_X _ _)
  change Y.val (e (b.symm (t i))) = r i
  rw [← hu,b.symm_apply_apply,show e (ht.aevalEquivField p) = hr.aevalEquivField p by simp [e]]
  exact hv

theorem lift_slopes (hi : AlgebraicIndependent F (joinCoordinates f g))
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤)
    (j : E ⊗[F] E →+* K) (hj : Function.Injective j) {r : I → K}
    (he : ∀ i, j (f i ⊗ₜ[F] (1 : E)) + r i*j (g ⊗ₜ[F] (1 : E)) =
      j ((1 : E) ⊗ₜ[F] f i)+r i*j ((1 : E) ⊗ₜ[F] g)) :
    ∃ u : M →+* K, (∀ i, u (t i) = r i) ∧ ∀ x : E, u (algebraMap E M x) = j (x ⊗ₜ[F] (1 : E)) := by
  letI : Algebra E K := (j.comp (algebraMap E (E ⊗[F] E))).toAlgebra
  let a : E ⊗[F] E →ₐ[E] K := { j with commutes' := fun _ => rfl }
  have hr := tensor_slopes hi a hj he
  obtain ⟨u,hu⟩ := rational_tuple ht hm hr
  exact ⟨u.toRingHom,hu,fun x => u.commutes x⟩

end Septic.Motions
