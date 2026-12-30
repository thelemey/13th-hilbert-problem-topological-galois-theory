import Septic.MotionsJoinedScalars
import Septic.MotionsMultipleBertini
import Septic.MotionsRationalTensorDomain

/-! Записка 61. §6. Целостность тензорного квадрата над полем полной матрицы общих гиперплоскостей. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F B M : Type} [Field F] [Field B] [Field M] [Algebra F B] [Algebra B M]
    [Algebra F M] [IsScalarTower F B M]
variable {E I J : Type} [Field E] [Algebra F E] [Algebra E B] [IsScalarTower F E B]
    [Fintype I] [Fintype J] {u : J → E} {g : E} {s : I → J} {a : I × J → B} {t : I → M}

theorem domain_restrict (D : IntermediateField F B) (L : IntermediateField D M)
    {N : IntermediateField F M} (he : L.restrictScalars F = N)
    (h : IsDomain (M ⊗[L] M)) : IsDomain (M ⊗[N] M) := by
  subst N
  exact h

noncomputable def matrixField (F : Type) [Field F] [Algebra F M]
    (a : I × J → B) (t : I → M) (u : J → E) (g : E) :=
  adjoin F (algebraMap B M '' Set.range a ∪
    Set.range (cutParameters t (rowFunctions a u) (algebraMap E B g)))

set_option maxHeartbeats 600000 in
theorem matrix_domain [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates (u ∘ s) g))
    (ha : AlgebraicIndependent E a) (hb : adjoin E (Set.range a) = ⊤)
    (ht : AlgebraicIndependent B t) (hm : adjoin B (Set.range t) = ⊤) :
    IsDomain (M ⊗[matrixField F a t u g] M) := by
  let D := adjoin F (Set.range a)
  let L := parameterField D t (rowFunctions a u) (algebraMap E B g)
  have he : L.restrictScalars F = matrixField F a t u g :=
    joined_scalars (Set.range a) _
  letI : IsDomain (B ⊗[D] B) := rational_tensor_domain (F:=F) ha hb
  exact domain_restrict D L he (multiple_domain (F:=D) (E:=B) (M:=M)
    (f:=rowFunctions a u) (g:=algebraMap E B g) (t:=t) (independent_rows hi ha) ht hm)

theorem matrix_bertini [IsDomain (E ⊗[F] E)]
    (hi : AlgebraicIndependent F (joinCoordinates (u ∘ s) g))
    (ha : AlgebraicIndependent E a) (hb : adjoin E (Set.range a) = ⊤)
    (ht : AlgebraicIndependent B t) (hm : adjoin B (Set.range t) = ⊤) :
    algebraicClosure (matrixField F a t u g) M = ⊥ := by
  letI := matrix_domain hi ha hb ht hm
  exact closed_of_tensor_domain

end Septic.Motions
