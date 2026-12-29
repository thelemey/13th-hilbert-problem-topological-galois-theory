import Septic.PairedCritical
import Septic.TargetDegree

/-! Записка 51. Оценка степени поля координат по конечному списку, содержащему орбиту. -/
namespace Septic.Parameters
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v : Valuation M ℤᵐ⁰} {w : Pic.Place F M}
    {a b : Option F} {S : Finset (Option F)} {d : Derivation F M M}
variable {X : Label → M} {i j : Label} {n : ℕ}
variable {k : Type} [Field k] [Algebra k F] {Y : Label → F}
open Quarter
variable {B : Frame F} {s t u w' p q : F}
open Descent
variable {G : Frame F} {r : F}
variable {K : Type} [Field K] [Algebra K F]

theorem data_degree [CharZero K] [IsAlgClosed F] [Algebra.IsAlgebraic K F]
    {ι : Type} [Finite ι] {Z : ι → F} {L : Finset (ι → F)}
    (h : ∀ σ : F ≃ₐ[K] F, σ ∘ Z ∈ L) :
    FiniteDimensional K (adjoin K (Set.range Z)) ∧
    finrank K (adjoin K (Set.range Z)) ≤ L.card := by
  let D := adjoin K (Set.range Z)
  letI : IsAlgClosure K F := ⟨inferInstance,inferInstance⟩
  letI : FiniteDimensional K D :=
    finiteDimensional_adjoin (S := Set.range Z)
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  let f (φ : D →ₐ[K] F) : L := ⟨φ.liftNormal F ∘ Z,h (AlgEquiv.ofBijective (φ.liftNormal F) (AlgHom.normal_bijective K F F _))⟩
  have he : Function.Injective f := by
    intro φ ψ he
    have hu : φ.liftNormal F ∘ Z = ψ.liftNormal F ∘ Z := congrArg Subtype.val he
    apply adjoin_algHom_ext K
    rintro a ⟨i,rfl⟩
    let x : D := ⟨Z i,subset_adjoin K _ (Set.mem_range_self i)⟩
    exact (φ.liftNormal_commutes F x).symm.trans ((congrFun hu i).trans
      (ψ.liftNormal_commutes F x))
  refine ⟨inferInstance,?_⟩
  rw [← AlgHom.card K D F]
  simpa using Fintype.card_le_of_injective f he

noncomputable def criticalField (K : Type) [Field K] [Algebra K F] (B : Frame F) :=
  adjoin K (Set.range (criticalData B))

end Septic.Parameters
