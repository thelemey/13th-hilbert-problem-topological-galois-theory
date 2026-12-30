import Septic.Composite
import Septic.Simple
import Septic.PlacesExtend

/-! Записка 59. §§3–4. Одного ненулевого приращения для каждого нетождественного элемента группы достаточно. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra K Ω]
open HasseWitt
variable {L E : IntermediateField K Ω} {ρ : A7 ≃* (L ≃ₐ[K] L)}
    {s : Set Ω} {V : ValuationSubring Ω}

def Tests (ρ : A7 ≃* (L ≃ₐ[K] L)) (s : Set Ω) : Prop :=
  ∀ g, g ≠ 1 → ∃ a : L, (ρ g a).val - a.val ∈ s

theorem finite_tests (ρ : A7 ≃* (L ≃ₐ[K] L)) :
    ∃ s : Set Ω, s.Finite ∧ 0 ∉ s ∧ Tests ρ s := by
  let I := {g : A7 // g ≠ 1}
  have hm (g : I) : ∃ a : L, (ρ g.val a).val ≠ a.val := by
    by_contra! h
    apply g.property
    apply ρ.injective
    rw [map_one]
    exact AlgEquiv.ext fun a => Subtype.ext (h a)
  choose a ha using hm
  let f (g : I) := (ρ g.val (a g)).val - (a g).val
  refine ⟨Set.range f,Set.finite_range f,?_,fun g hg => ⟨a ⟨g,hg⟩,Set.mem_range_self (⟨g,hg⟩ : I)⟩⟩
  rintro ⟨g,hg⟩
  exact ha g (sub_eq_zero.mp hg)

def Approximates (s : Set Ω) (E : IntermediateField K Ω) (V : ValuationSubring Ω) : Prop :=
  ∀ z ∈ s, ∃ y ∈ E, Reduces V (z / y) 1

theorem Tests.difference (h : Tests ρ s) (ha : Approximates s E V)
    (π : A7 ≃* (composite L E ≃ₐ[E] composite L E))
    (hπ : ∀ g a, π g (toComposite L E a) = toComposite L E (ρ g a))
    (σ : composite L E ≃ₐ[E] composite L E) (hs : σ ≠ 1) :
    ∃ (x : composite L E) (b : E), Reduces (restrictPlace (composite L E) V)
      ((σ x - x) / algebraMap E (composite L E) b) 1 := by
  obtain ⟨g,rfl⟩ := π.surjective σ
  obtain ⟨a,hta⟩ := h g (fun he => hs (by rw [he,map_one]))
  obtain ⟨y,hy,hr⟩ := ha _ hta
  let M := composite L E
  let b : E := ⟨y,hy⟩
  refine ⟨toComposite L E a,b,?_⟩
  rw [hπ]
  let z : M := (toComposite L E (ρ g a) - toComposite L E a) / algebraMap E M b
  obtain ⟨j,hj⟩ := restrict_residue M V
  have hh : Reduces V (algebraMap M Ω z) 1 := hr
  let t : restrictPlace M V := ⟨z,hj.reflect hh⟩
  refine ⟨t,rfl,j.injective ?_⟩
  rw [map_one]
  exact (hj t).unique hh

end Septic.Places
