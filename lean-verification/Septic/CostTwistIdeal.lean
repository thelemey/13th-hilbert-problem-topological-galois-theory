import Septic.CostTwistDescend

/-! Записка 60. §4. Равенство идеалов после расширения скаляров с поля коэффициентов. -/
namespace Septic.Cost
open Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {F : IntermediateField k M}
open MvPolynomial

variable [CharZero M] [IsAlgClosed M]

theorem PermutesRoots.ideal (hx : PermutesRoots F x) (hb : ∀ u, B u ∈ F) :
    ∃ Q : Fin m → RootRing F (m+1),
      (∀ j, MvPolynomial.map (algebraMap F M) (Q j) =
        aeval (linearRow (twisted x B)) (esymm (Fin n) M (j.val+1))) ∧
      Ideal.map (MvPolynomial.map (algebraMap F M))
        (Ideal.span (insert (X 0-1) (Set.range Q))) = sectionIdeal (twisted x B) := by
  choose Q hQ using fun j : Fin m => hx.slice hb (j.val+1)
  refine ⟨Q,hQ,?_⟩
  rw [Ideal.map_span,Set.image_insert_eq,← Set.range_comp,map_sub,map_one,map_X,sectionIdeal]
  simp only [Function.comp_def,hQ]

theorem PermutesRoots.cone_ideal (hx : PermutesRoots F x) (m : ℕ) :
    ∃ Q : Fin m → RootRing F n,
      (∀ j, MvPolynomial.map (algebraMap F M) (Q j) =
        aeval (rootForm x) (esymm (Fin n) M (j.val+1))) ∧
      Ideal.map (MvPolynomial.map (algebraMap F M)) (Ideal.span (Set.range Q)) =
        Ideal.map (aeval (rootForm x) : RootRing M n →ₐ[M] RootRing M n)
          (Ideal.span (Set.range fun j : Fin m => esymm (Fin n) M (j.val+1))) := by
  choose Q hQ using fun j : Fin m => hx.cone (j.val+1)
  refine ⟨Q,hQ,?_⟩
  rw [Ideal.map_span,Ideal.map_span,← Set.range_comp,← Set.range_comp]
  simp only [Function.comp_def,hQ]

end Septic.Cost
