import Septic.BertiniPencil
import Septic.HasseChangeBasis

/-! Записка 61. §6. Одновременный вариант теоремы Бертини. Независимость наклонов секущих. -/
namespace Septic.Motions
open IntermediateField
open scoped Classical IntermediateField TensorProduct
variable {F E M K I : Type} [Field F] [Field E] [Field M] [Field K] [Finite I]
    [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    {t : I → M} {f : I → E} {g : E}

def joinCoordinates {R : Type} (x : I → R) (y : R) : Option I → R
  | none => y
  | some i => x i

omit [Algebra F E] [Algebra E M] [Algebra F M] [IsScalarTower F E M] in
theorem secant_slopes [Algebra E K] {x : I → K} {y : K} {r : I → K}
    (hi : AlgebraicIndependent E (joinCoordinates x y))
    (he : ∀ i, algebraMap E K (f i) + r i * algebraMap E K g = x i + r i*y) :
    AlgebraicIndependent E r := by
  let L := adjoin E (Set.range (joinCoordinates r y))
  have hy : y ∈ L := subset_adjoin _ _ (Set.mem_range_self none)
  have hr (i : I) : r i ∈ L := subset_adjoin _ _ (Set.mem_range_self (some i))
  have hc : AlgebraicIndependent E (joinCoordinates r y) := by
    apply HasseWitt.independent_generators hi
    rintro (_|i)
    · exact hy
    change x i ∈ L
    rw [show x i = algebraMap E K (f i) + r i * algebraMap E K g - r i*y from
      by rw [he,add_sub_cancel_right]]
    exact L.sub_mem (L.add_mem (L.algebraMap_mem _) (L.mul_mem (hr i) (L.algebraMap_mem _)))
      (L.mul_mem (hr i) hy)
  exact hc.comp some (fun _ _ he => Option.some.inj he)

theorem tensor_slopes [Algebra E K] (hi : AlgebraicIndependent F (joinCoordinates f g))
    (j : E ⊗[F] E →ₐ[E] K) (hj : Function.Injective j) {r : I → K}
    (he : ∀ i, j (f i ⊗ₜ[F] (1 : E)) + r i*j (g ⊗ₜ[F] (1 : E)) =
      j ((1 : E) ⊗ₜ[F] f i)+r i*j ((1 : E) ⊗ₜ[F] g)) : AlgebraicIndependent E r := by
  have hh : AlgebraicIndependent E
      (joinCoordinates (fun i => j ((1:E) ⊗ₜ[F] f i)) (j ((1:E) ⊗ₜ[F] g))) := by
    convert (tensor_independent hi).map' (f:=j) hj using 1
    funext l;cases l <;> rfl
  apply secant_slopes (f:=f) (g:=g) hh
  intro i
  rw [← j.commutes,← j.commutes]
  exact he i

end Septic.Motions
