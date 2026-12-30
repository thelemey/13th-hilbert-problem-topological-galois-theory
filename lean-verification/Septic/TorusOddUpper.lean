import Septic.TorusPairDescent
import Septic.TorusRootAction

/-! Записка 57. §4. Точный минимум числа параметров общего уравнения при нечётной степени расширения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}

open Descent

variable [CharZero Ω] (hi : AlgebraicIndependent k x)

include hi

theorem odd_upper :
    ∃ E, unorderedField k x ≤ E ∧ Odd (extensionDegree (unorderedField k x) E) ∧
      Descends E x (n/2) := by
  let K := unorderedField k x
  let L := generated K x
  obtain ⟨hd,hg,π,hπ⟩ := ordered_field k hi.injective
  let P : Sylow 2 (L ≃ₐ[K] L) := Classical.arbitrary _
  let H := P.toSubgroup
  let ρ := π.comp H.subtype
  obtain ⟨a,ha⟩ := matching P.isPGroup' ρ
  refine ⟨fixedBase H,fixedBase_le H,?_,
    pair_descent H le_rfl (inside K x) (fun _ => rfl) hi ρ (fun g => hπ g.val) ha⟩
  rw [fixedBase_degree]
  exact Nat.not_even_iff_odd.mp (fun h => P.not_dvd_index (even_iff_two_dvd.mp h))

theorem odd_dimension [CharZero k] [IsAlgClosed k] :
    IsLeast {d | ∃ E, unorderedField k x ≤ E ∧
      Odd (extensionDegree (unorderedField k x) E) ∧ Descends E x d} (n/2) := by
  refine ⟨odd_upper hi,?_⟩
  rintro d ⟨E,he,ho,hd⟩
  exact direct_odd hi he ho hd

omit hi in
theorem odd_seven [CharZero k] [IsAlgClosed k] {x : Fin 7 → Ω} (hi : AlgebraicIndependent k x) :
    IsLeast {d | ∃ E, unorderedField k x ≤ E ∧
      Odd (extensionDegree (unorderedField k x) E) ∧ Descends E x d} 3 :=
  odd_dimension hi

end Septic.Torus
