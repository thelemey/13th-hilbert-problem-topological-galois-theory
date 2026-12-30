import Mathlib.Algebra.MvPolynomial.Eval

/-! Записка 04. §7, лемма 4. Конечный набор констант для спуска уравнений. -/
namespace Septic.CurveIndex
open MvPolynomial
open scoped Classical
variable {C₀ I J : Type} [Field C₀] {P : Ideal (MvPolynomial I C₀)} {r : ℕ}

def DefinedOverSet (T : Set C₀) (p : MvPolynomial I C₀) : Prop :=
  ∀ (F : Type) [Field F] [Algebra F C₀], T ⊆ Set.range (algebraMap F C₀) →
    ∃ f : MvPolynomial I F, MvPolynomial.map (algebraMap F C₀) f = p

theorem finite_coefficients (p : MvPolynomial I C₀) :
    ∃ T : Set C₀, T.Finite ∧ DefinedOverSet T p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{a},Set.finite_singleton a,?_⟩
    intro F _ _ h
    obtain ⟨c,rfl⟩ := h (Set.mem_singleton a)
    exact ⟨C c,map_C _ _⟩
  | add p q hp hq =>
    obtain ⟨T,ht,h₁⟩ := hp
    obtain ⟨U,hu,h₂⟩ := hq
    refine ⟨T ∪ U,ht.union hu,?_⟩
    intro F _ _ h
    obtain ⟨a,rfl⟩ := h₁ F (Set.subset_union_left.trans h)
    obtain ⟨b,rfl⟩ := h₂ F (Set.subset_union_right.trans h)
    exact ⟨a+b,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨T,ht,h₁⟩ := hp
    refine ⟨T,ht,?_⟩
    intro F _ _ h
    obtain ⟨a,rfl⟩ := h₁ F h
    exact ⟨a*X i,by rw [map_mul,map_X]⟩

theorem finite_family_coefficients [Finite J] (p : J → MvPolynomial I C₀) :
    ∃ T : Set C₀, T.Finite ∧ ∀ j, DefinedOverSet T (p j) := by
  choose B hb he using fun j => finite_coefficients (p j)
  refine ⟨⋃ j, B j,Set.finite_iUnion hb,?_⟩
  intro j F _ _ h
  exact he j F ((Set.subset_iUnion B j).trans h)

end Septic.CurveIndex
