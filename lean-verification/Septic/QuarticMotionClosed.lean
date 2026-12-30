import Septic.QuarticMotionStabilizer
import Septic.AmbientFixed

/-! Записка 62. §4. От совпадения стабилизаторов к критерию принадлежности надполю базы. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable [CharZero M] [IsAlgClosed k]
variable (hf : Family k 7 3 (septic a b z)) (hx : RootLabels a b z x)
    (hd : D ≠ 0) (hy : Function.Injective (values x (quartic u v w)))
    (hs : ∀ l, D (normed (values x (quartic u v w)) 0 1 l) = 0)
include hf hx hd hy hs

theorem normalized_closed [IsAlgClosed M] {e : Fin 3}
    (he : D (parameters (septic a b z) 3 e) = 1)
    {F : IntermediateField k M} (ha : a ∈ F) (hb : b ∈ F) (hz : z ∈ F) :
    (∀ i, D (parameters (septic a b z) 3 i) ∈ F) ↔ u ∈ F ∧ v ∈ F ∧ w ∈ F := by
  let p := parameters (septic a b z) 3
  have fix (σ : M ≃ₐ[F] M) (y : M) (h : y ∈ F) : σ y = y := σ.commutes ⟨y,h⟩
  have hh (σ : M ≃ₐ[F] M) :
      (∀ i, σ (D (p i)) = D (p i)) ↔ σ u = u ∧ σ v = v ∧ σ w = w :=
    stabilizer hf hx hd hy hs he (σ.restrictScalars k) (fix σ a ha) (fix σ b hb) (fix σ z hz)
  constructor
  · intro hm
    have hc (σ : M ≃ₐ[F] M) := (hh σ).mp (fun i => fix σ _ (hm i))
    exact ⟨Descent.fixed_over (fun σ => (hc σ).1),Descent.fixed_over (fun σ => (hc σ).2.1),
      Descent.fixed_over (fun σ => (hc σ).2.2)⟩
  rintro ⟨hu,hv,hw⟩ i
  exact Descent.fixed_over fun σ =>
    (hh σ).mpr ⟨fix σ _ hu,fix σ _ hv,fix σ _ hw⟩ i

end Septic.QuarticMotion
