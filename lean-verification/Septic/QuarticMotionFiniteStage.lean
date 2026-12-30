import Septic.QuarticMotionCoefficientDegree

/-! Записка 62. §9. Конечность полного поля этапа над размеченным полем. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}

theorem Setting.finite_stage (s : Setting E a b z x) :
    FiniteDimensional (septicField k a b z x) M := by
  let K := orientedBase k a b z x
  let L := septicField k a b z x
  letI := s.galois
  obtain ⟨ρ,_⟩ := s.group
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  have he : adjoin K (E : Set M) = extendScalars s.base := adjoin_self K (extendScalars s.base)
  letI : FiniteDimensional K (adjoin K (E : Set M)) := by rw [he]; exact s.finite
  have hi : adjoin K (E : Set M) ⊓ L = ⊥ := by
    rw [he]
    exact stage_inter L s.base s.disjoint
  obtain ⟨hf,_⟩ := degree_identity hi
  let T := adjoin (L.restrictScalars k) (E : Set M)
  letI : FiniteDimensional (L.restrictScalars k) T := hf
  change FiniteDimensional (L.restrictScalars k) M
  have ht : T.restrictScalars k = ⊤ := by
    unfold T
    rw [restrictScalars_adjoin_eq_sup,adjoin_self,sup_comm]
    exact s.composite
  exact Module.Finite.of_surjective T.val.toLinearMap (fun y =>
    ⟨⟨y,show y ∈ T.restrictScalars k from ht.symm ▸ mem_top⟩,rfl⟩)

end Septic.QuarticMotion
