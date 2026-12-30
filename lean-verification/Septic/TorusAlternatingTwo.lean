import Septic.TorusEvenPairs
import Septic.TorusOddUpper

/-! Записка 57. §4. Значение при p = 2 для общей ориентированной септики. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x y : Label → Ω} {K E F : IntermediateField k Ω}
    {G : Type} [Group G] {π : G →* Equiv.Perm Label} {a : Label → Label}

open Descent

def PrimeDescent (K : IntermediateField k Ω) (x : Label → Ω) (p d : ℕ) : Prop :=
  ∃ E, K ≤ E ∧ ¬ p ∣ extensionDegree K E ∧ Descends E x d

variable [CharZero Ω] (hi : AlgebraicIndependent k x)
include hi

theorem even_upper : PrimeDescent ((orientation 7).base k x) x 2 2 := by
  let K := (orientation 7).base k x
  let L := generated K x
  have he : unorderedField k x ≤ K := le_sup_left
  obtain ⟨hd,hg,π,hπ⟩ := ordered_above he hi.injective
  let P : Sylow 2 (L ≃ₐ[K] L) := Classical.arbitrary _
  let H := P.toSubgroup
  let ρ := π.comp H.subtype
  obtain ⟨a,ha⟩ := matching P.isPGroup' ρ
  refine ⟨fixedBase H,fixedBase_le H,?_,
    even_pair_descent H le_rfl (inside K x) (fun _ => rfl) hi ρ (fun g => hπ g.val) ha⟩
  rw [fixedBase_degree]
  exact P.not_dvd_index

theorem alternating_two [CharZero k] [IsAlgClosed k] :
    IsLeast {d | PrimeDescent ((orientation 7).base k x) x 2 d} 2 := by
  refine ⟨even_upper hi,?_⟩
  rintro d ⟨E,he,ho,hd⟩
  exact oriented_direct hi he (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ho)) hd

end Septic.Torus
