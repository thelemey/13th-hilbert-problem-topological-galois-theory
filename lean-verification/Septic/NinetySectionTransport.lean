import Septic.LiftSection
import Septic.AlgebraicTransport

/-! Записка 52. Перенос алгебраических констант общего сечения в надполе. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical IntermediateField
variable {F A P : Type} [Field F] [Field A] [Field P]
    [Algebra A P] [Algebra F P] {r q : A} {t : P}

theorem section_transport {Z Ω : Type} [Field Z] [Field Ω] [Algebra Z Ω]
    [Algebra A Z] [Algebra P Ω] [Algebra A Ω] [Algebra F Ω]
    [IsScalarTower A P Ω] [IsScalarTower A Z Ω] [IsScalarTower F P Ω]
    {a : P} (ha : IsAlgebraic (sectionField F t r q) a) :
    IsAlgebraic (sectionField F (algebraMap P Ω t) (algebraMap A Z r) (algebraMap A Z q))
      (algebraMap P Ω a) := by
  let D := sectionField F (algebraMap P Ω t) (algebraMap A Z r) (algebraMap A Z q)
  refine transport_adjoin (algebraMap P Ω) ?_ ?_ ha
  · intro c
    rw [← IsScalarTower.algebraMap_apply F P Ω]
    exact algebraic_mem_of (D.algebraMap_mem c)
  · rintro _ (rfl|h)
    · exact algebraic_mem_of (subset_adjoin F _ (Set.mem_insert _ _))
    rw [Set.mem_singleton_iff.mp h]
    apply algebraic_mem_of
    have he : algebraMap P Ω (intercept t r q) =
        intercept (algebraMap P Ω t) (algebraMap A Z r) (algebraMap A Z q) := by
      unfold intercept
      rw [map_add,map_mul,← IsScalarTower.algebraMap_apply A P Ω,
        ← IsScalarTower.algebraMap_apply A P Ω,← IsScalarTower.algebraMap_apply A Z Ω,
        ← IsScalarTower.algebraMap_apply A Z Ω]
    rw [he]
    exact subset_adjoin F _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem generated_fixed {Ω : Type} [Field Ω] (u v : P →+* Ω) {S : Set P}
    (gen : adjoin A S = ⊤)
    (h : ∀ a : A, u (algebraMap A P a) = v (algebraMap A P a))
    (hs : ∀ a ∈ S, u a = v a) (a : P) : u a = v a :=
  tensor_eq_on_adjoin u v h hs ⟨a,by rw [gen]; trivial⟩

end Septic.Ninety
