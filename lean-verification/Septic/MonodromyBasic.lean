import Septic.MonodromyHorizontal
import Septic.PullbackBasis

/-! Записка 53. §3. Для регулярного расширения замкнутая горизонтальная форма определена над полем параметров. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {ω η : Ω[X⁄k]} {N : IntermediateField k X} {n : ℕ} {x : Fin n → X}

variable [CharZero X]

theorem basic (h : Horizontal N ω) (hc : Closed ω)
    (hr : algebraicClosure N X = ⊥) (hn : Algebra.trdeg k N = n) :
    ∃ a b : Fin n → N, ω = ∑ i, (a i).val • D k X (b i).val := by
  obtain ⟨b,hb⟩ := finite_coordinates hn
  let x := N.val ∘ b
  have hx (i) : x i ∈ N := (b i).property
  have ht (a) (ha : a ∈ N) : IsAlgebraic (adjoin k (Set.range x)) a :=
    pullback_basis hb (AlgEquiv.refl : X ≃ₐ[k] X) (y:=x) (fun _ => rfl) (⟨a,ha⟩ : N)
  obtain ⟨p,hp⟩ := coordinates_of_independent (hb.1.map' N.val.injective)
  exact ⟨fun i => ⟨_,horizontal_coefficients hx ht hp hr h hc i⟩,b,
    horizontal_expansion ht hp h⟩

end Septic.Monodromy
