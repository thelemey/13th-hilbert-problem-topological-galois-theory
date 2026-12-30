import Septic.MotionsRationalTensorMap

/-! Записка 61. §6. Целостность тензорного квадрата сохраняется при добавлении независимых переменных к обоим полям. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}
open MvPolynomial

private theorem regular_tensor_sides {A B : Type} [CommRing A] [IsDomain A]
    [Field B] [Algebra B M] {j : A →+* M ⊗[B] M} (hj : Function.Injective j)
    (pl : ∀ a : M, RegularFraction j (a ⊗ₜ[B] (1 : M)))
    (pr : ∀ a : M, RegularFraction j ((1 : M) ⊗ₜ[B] a)) : IsDomain (M ⊗[B] M) := by
  apply RegularFraction.domain hj
  intro z
  induction z with
  | zero => simpa only [map_zero] using RegularFraction.image j 0
  | tmul a b =>
    have hh := (pl a).mul (pr b)
    rwa [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hh
  | add a b ha hb => exact ha.add hb



private theorem parameter_side {A R : Type} [CommRing A] [CommRing R] {j : A →+* R}
    (l : M →+* R) (hm : adjoin E (Set.range t) = ⊤)
    (hl : ∀ a, ∃ b, j b = l (algebraMap E M a))
    (ht : ∀ i, ∃ b, j b = l (t i)) (x : M) : RegularFraction j (l x) := by
  apply rational_fractions l _ _ hm x
  · intro a
    obtain ⟨b,hb⟩ := hl a
    rw [← hb]; exact .image j _
  rintro _ ⟨i,rfl⟩
  obtain ⟨b,hb⟩ := ht i
  rw [← hb]; exact .image j _

set_option maxHeartbeats 650000 in
theorem rational_tensor_domain [IsDomain (E ⊗[F] E)]
    (ht : AlgebraicIndependent E t) (hm : adjoin E (Set.range t) = ⊤) :
    IsDomain (M ⊗[adjoin F (Set.range t)] M) := by
  let D := adjoin F (Set.range t)
  let R := M ⊗[D] M
  let l : M →ₐ[D] R := Algebra.TensorProduct.includeLeft
  let r : M →ₐ[D] R := Algebra.TensorProduct.includeRight
  obtain ⟨j,hj,hc,hx⟩ := tuple_tensor_map (F:=F) ht hm
  have he (i : I) : l (t i) = r (t i) :=
    scalar_tensors D M (⟨t i,subset_adjoin F _ (Set.mem_range_self i)⟩ : D)
  have hl (a : E) : j (C (a ⊗ₜ[F] (1:E))) = l (algebraMap E M a) := by
    rw [hc,map_one];rfl
  have hr (a : E) : j (C ((1:E) ⊗ₜ[F] a)) = r (algebraMap E M a) := by
    rw [hc,map_one];rfl
  refine regular_tensor_sides (A:=MvPolynomial I (E ⊗[F] E)) (M:=M) (B:=D) (j:=j) hj ?_ ?_
  · exact parameter_side (A:=MvPolynomial I (E ⊗[F] E)) (j:=j) l.toRingHom hm
      (fun a => ⟨_,hl a⟩) (fun i => ⟨_,hx i⟩)
  exact parameter_side (A:=MvPolynomial I (E ⊗[F] E)) (j:=j) r.toRingHom hm
    (fun a => ⟨_,hr a⟩) (fun i => ⟨_,(hx i).trans (he i)⟩)

end Septic.Motions
