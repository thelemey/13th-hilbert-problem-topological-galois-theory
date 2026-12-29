import Septic.NinetyTensorProduct
import Septic.NinetyTensorDegree

/-! Записка 52. Независимость на произведении даёт точное равенство степеней в двух полях констант. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M P K T : Type} [Field k] [Field M] [Field P] [Field K] [Field T]
    [Algebra k M] [Algebra k P] [Algebra P K] [Algebra k K] [IsScalarTower k P K]
    [Algebra k T] [Algebra P T] [IsScalarTower k P T]
variable {N : Type} [Field N] [Algebra k N] [Algebra K N] [Algebra P N]
    [IsScalarTower k K N] [IsScalarTower k P N] [IsScalarTower P K N]

omit [IsScalarTower k P N] in
theorem change_injective (i : M →ₐ[k] T) (j : M →ₐ[k] N) (f : T →ₐ[P] N)
    (he : ∀ x, f (i x) = j x) (hi : Function.Injective (tensorEval K j)) :
    Function.Injective (tensorChange (P:=P) K i) := by
  let ψ := tensorEval K f
  have hh (t) : ψ (tensorChange (P:=P) K i t) = tensorEval K j t := by
    induction t with
    | zero => simp
    | tmul a b =>
      unfold ψ
      rw [tensorChange_elem,tensorEval_tmul,he,tensorEval_tmul]
    | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  intro x y h
  exact hi ((hh x).symm.trans ((congrArg ψ h).trans (hh y)))

omit [IsScalarTower k P N] in
theorem compositum_field [IsAlgClosed k] [Algebra.IsAlgebraic P K]
    (i : M →ₐ[k] T) (j : M →ₐ[k] N) (f : T →ₐ[P] N)
    (h : adjoin P (Set.range i) = ⊤)
    (he : ∀ x, f (i x) = j x) (hi : Function.Injective (tensorEval K j)) :
    IsField (K ⊗[P] T) := by
  letI : IsDomain (K ⊗[k] M) := integral_product k K M
  letI : IsDomain (K ⊗[P] T) :=
    RegularFraction.domain (j:=(tensorChange (P:=P) K i).toRingHom)
      (change_injective i j f he hi) (tensor_fractions i h)
  exact Algebra.TensorProduct.isField_of_isAlgebraic P K T (.inl inferInstance)

omit [IsScalarTower k P N] in
theorem compositum_degree [IsAlgClosed k] [Algebra.IsAlgebraic P K]
    (i : M →ₐ[k] T) (j : M →ₐ[k] N) (f : T →ₐ[P] N)
    (h : adjoin P (Set.range i) = ⊤) (gen : adjoin K (Set.range j) = ⊤)
    (he : ∀ x, f (i x) = j x) (hi : Function.Injective (tensorEval K j)) (r : T) :
    finrank K⟮f r⟯ N = finrank P⟮r⟯ T := by
  have hg : adjoin K (Set.range f) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← gen]
    apply adjoin.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨_,he x⟩
  exact parameter_unchanged (compositum_field i j f h he hi) hg r

end Septic.Ninety
