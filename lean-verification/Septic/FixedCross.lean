import Septic.StableDegree
import Septic.PairedAction
import Septic.CrossAction

/-! Записка 50. Неподвижные элементы D и LD вычисляются внутри общей ступени. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {T : IntermediateField E M} [IsGalois E T]

theorem fixed_intersection (π : A7 ≃* (T ≃ₐ[E] T)) (z : T) :
    z.val ∈ E ⊓ D ↔ z.val ∈ D ∧ ∀ g : A7, π g z = z := by
  constructor
  · rintro ⟨he,hd⟩
    exact ⟨hd,fun g => (π g).commutes (⟨_,he⟩ : E)⟩
  rintro ⟨hd,ha⟩
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E T
  have hh : z ∈ Set.range (algebraMap E T) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g,rfl⟩ := π.surjective σ
    exact ha g
  obtain ⟨e,rfl⟩ := hh
  exact ⟨e.property,hd⟩

theorem fixed_cross (π : A7 ≃* (T ≃ₐ[E] T)) {X : Label → T} (hp : PermutesSeven π X)
    (hx : ∀ i, (X i).val = x i) (ha : PairedAction E x t)
    (hi : Function.Injective x) (ht : Function.Injective t)
    (hl : crossField k t ≤ T.restrictScalars k) :
    let D := crossField k t
    let J := E ⊓ D
    let V := extendScalars (show J ≤ D from inf_le_right)
    extensionDegree J D = Nat.card A7 ∧ IsGalois J V ∧ Nonempty (A7 ≃* (V ≃ₐ[J] V)) := by
  letI : Normal E T := IsGalois.to_normal
  have hr : Realizes E t := by
    intro g
    obtain ⟨σ,_,hs⟩ := ha g
    exact ⟨σ,hs⟩
  have hn : normalized t 3 ∉ E :=
    fun h => normalized_outside hr ht (mem_bot.mpr ⟨⟨_,h⟩,rfl⟩)
  have hs : StableInside T (crossField k t) := by
    intro σ z hz
    obtain ⟨g,rfl⟩ := π.surjective σ
    obtain ⟨τ,hτ,hu⟩ := ha.stable hi ht π hp hx g
    rw [hτ]
    exact hu _ hz
  exact stable_degree π hl hs (subset_adjoin k _ ⟨3,rfl⟩) hn

end Septic.Descent
