import Septic.MotionsRealizePoint
import Septic.MotionsModelPermutations
import Septic.MotionsMatrixBasis

/-! Записка 61. §6. Выбор матрицы после фиксации модели фактора и спуск данных о корнях. -/
namespace Septic.Motions
open IntermediateField Polynomial
open scoped Classical IntermediateField
variable {k E H : Type} [Field k] [Field E] [Group H] [Algebra k E]
    {σ : H →* (E ≃ₐ[k] E)} {n m d : ℕ} {x : Fin n → E} {f : E[X]}
variable {S : Set E} {G : Subgroup (Equiv.Perm (Fin n))}
variable {F : Type} [Field F] [Algebra F k] [Algebra F E] [IsScalarTower F k E]
    {i : Fin n} {u : ℕ → k} {e : ℕ}
    {T : Finset (MvPolynomial (Fin n) F)} {B : Finset (MvPolynomial T F)}

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 1300000 in
theorem QuotientModel.model_section [Infinite F] [CharZero E] [IsAlgClosed k]
    (h : QuotientModel G i e T B) (hf : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ a, eval (x a) f = 0)
    (hr : n-1-(d+1) ≤ m) (hl : d+1+1 < n)
    (hm : Set.range x ⊆ S) (he : adjoin k S = ⊤) (hs : ∀ s, ∀ a ∈ S, σ s a ∈ S)
    (hg : ∀ s, ∃ g : G, ∀ j, σ s (x j) = x (g.val j))
    (hu : IsTranscendenceBasis F u)
    (ha : AlgebraicIndependent (adjoin F S) (algebraMap k E ∘ u)) :
    ExactSection σ x (d+1) := by
  obtain ⟨K,_,_,_,_,_,_,_,_,v,hv,hv'⟩ := matrix_basis (Fin d × T) hu ha
  let L := adjoin K S
  letI : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=K) (A:=L) fun _ => rfl
  letI := IsScalarTower.of_algebraMap_eq (R:=F) (S:=L) (A:=E) fun a => by
    rw [IsScalarTower.algebraMap_apply F K E];rfl
  obtain ⟨y,ρ,hy,hxy,ht,ht',hg'⟩ := model_permutations K hi hm he hs hg
  have hj (a : Fin n) : eval (algebraMap L E (y a)) f = 0 := by
    rw [show algebraMap L E (y a) = x a from congrFun hxy a,hx]
  rw [← hxy]
  exact h.realize hf hy hj hr hl ht ht' hg' hv hv'

end Septic.Motions
