import Septic.SectionRank
import Septic.BaseFour
import Septic.PullbackBasis
import Septic.DoubleSection

/-! Записка 44, §9. Четыре независимых элемента дают два
критические точки и два свободных наклона. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {p q t u : Ω} {A : IntermediateField F Ω}

noncomputable abbrev parameterModel (A : IntermediateField F Ω) (p q : Ω) :=
  A⟮p,q⟯.restrictScalars F

theorem separate_parameters (hi : AlgebraicIndependent A ![u,t,q,p]) :
    Transcendental A p ∧ Transcendental A⟮p⟯ q ∧
    Transcendental (parameterModel A p q) t ∧
    Transcendental (parameterModel A p q)⟮t⟯ u := by
  let E := parameterModel A p q
  refine ⟨hi.transcendental 3,?_,?_,?_⟩
  · have hh := hi.transcendental_adjoin (s := {3}) (i := 2) (by simp)
    rw [Set.image_singleton] at hh
    exact IntermediateField.transcendental_adjoin_iff.mpr hh
  · have hh := hi.transcendental_adjoin (s := {3,2}) (i := 1) (by simp)
    rw [Set.image_insert_eq,Set.image_singleton] at hh
    change Transcendental A⟮p,q⟯ t
    exact IntermediateField.transcendental_adjoin_iff.mpr hh
  · have hh := hi.transcendental_adjoin (s := {3,2,1}) (i := 0) (by simp)
    rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton] at hh
    have hu : Transcendental (adjoin A {p,q,t}) u :=
      IntermediateField.transcendental_adjoin_iff.mpr hh
    have he : (A⟮p,q⟯⟮t⟯).restrictScalars A = adjoin A {p,q,t} := by
      rw [adjoin_adjoin_left]
      congr 1
      ext a
      simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
    have hv := congrArg (fun S : IntermediateField A Ω => Transcendental S u) he
    exact hv.mpr hu

theorem parameterModel_mem {a : Ω} (ha : a ∈ A) : a ∈ parameterModel A p q :=
  A⟮p,q⟯.algebraMap_mem (⟨a,ha⟩ : A)

theorem parameterModel_eq (F : Type) [Field F] [Algebra F Ω] (x : Label → Ω) (p q : Ω) :
    parameterModel (labelField F x) p q = adjoin F (Set.range x ∪ {p,q}) :=
  adjoin_adjoin_left _ _ _

end Septic
