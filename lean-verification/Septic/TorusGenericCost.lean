import Septic.TorusAxesCost
import Septic.TorusGenericRank
import Septic.WildTower

/-! Записка 57. §§2,4. Число аргументов общего уравнения при произвольной степени предварительного расширения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

open Descent

variable [CharZero k] [CharZero Ω] [IsAlgClosed k]
    (ha : AlgebraicIndependent k x)

include ha

theorem generic_cost (he : unorderedField k x ≤ E) (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    2 ^ (n/2-u.sum) ∣ extensionDegree (unorderedField k x) E := by
  rw [← trivial_base] at he ⊢
  exact (generic_axes k n).degree ha he hr hf

theorem oriented_cost (he : (orientation n).base k x ≤ E)
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    2 ^ (2*(n/4)-u.sum) ∣ extensionDegree ((orientation n).base k x) E :=
  (oriented_axes k n).degree ha he hr hf

theorem generic_odd (he : unorderedField k x ≤ E) (ho : Odd (extensionDegree (unorderedField k x) E))
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) : n/2 ≤ u.sum := by
  rw [← trivial_base] at he ho
  exact (generic_axes k n).odd ha he ho hr hf

theorem oriented_odd (he : (orientation n).base k x ≤ E)
    (ho : Odd (extensionDegree ((orientation n).base k x) E))
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) : 2*(n/4) ≤ u.sum :=
  (oriented_axes k n).odd ha he ho hr hf

theorem generic_bound (hr : Route (unorderedField k x) F u) (hf : ∀ i, x i ∈ F) :
    n/2 ≤ u.sum :=
  generic_odd ha le_rfl (by rw [Wild.degree_self];exact odd_one) hr hf

theorem oriented_bound (hr : Route ((orientation n).base k x) F u) (hf : ∀ i, x i ∈ F) :
    2*(n/4) ≤ u.sum :=
  oriented_odd ha le_rfl (by rw [Wild.degree_self];exact odd_one) hr hf

omit ha in
theorem generic_seven {x : Fin 7 → Ω} (ha : AlgebraicIndependent k x)
    (he : unorderedField k x ≤ E) (ho : Odd (extensionDegree (unorderedField k x) E))
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) : 3 ≤ u.sum :=
  generic_odd ha he ho hr hf

omit ha in
theorem oriented_seven {x : Fin 7 → Ω} (ha : AlgebraicIndependent k x)
    (he : (orientation 7).base k x ≤ E) (ho : Odd (extensionDegree ((orientation 7).base k x) E))
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) : 2 ≤ u.sum :=
  oriented_odd ha he ho hr hf

end Septic.Torus
