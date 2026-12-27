import Septic.FiberTransport
import Septic.FiberBalance

/-! Записка 45. Границы рода при явных геометрических предпосылках.
Условие полноты касается всех нормированных мест диагонали.
Замкнутость разбиений относительно перестановок доказана ниже. -/
namespace Septic
open Finset
open scoped WithZero
variable {ι k M : Type} [Field k] [Field M] [Algebra k M]
    {S : Finset ι} {V : ι → Valuation M ℤᵐ⁰} {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ}

structure CoversDiagonal (D : IntermediateField k M) (S : Finset ι)
    (V : ι → Valuation M ℤᵐ⁰) (p q : M) : Prop where
  normalized : ∀ P ∈ S, Function.Surjective (V P)
  cover : ∀ v : Valuation M ℤᵐ⁰, Function.Surjective v →
    (∀ a ∈ D, a ∈ v.valuationSubring) → 0 < diagonalOrder v p q → ∃ P ∈ S, V P = v

namespace FiberFamily
variable (h : FiberFamily (fiberBase k y) S V y t p q s g)
    (c : CoversDiagonal (fiberBase k y) S V p q) (r : Realizes k y)
    (hi : Function.Injective y)
include h c r hi

theorem orbits {d : ι → SignProfile}
    (hd : ∀ P ∈ diagonalSet S V p q, ProfileAt (V P) y t p q (d P)) :
    SignOrbits (diagonalSet S V p q) d := by
  intro P hp a
  obtain ⟨hp',ho⟩ := mem_filter.mp hp
  obtain ⟨v,hv,hc,R⟩ := transport_place r hi (c.normalized P hp') (h.constants P hp') a
  have he := R.diag h.toBranchFiber (h.integral P hp') (h.sep P hp')
    (fun i => hc _ (h.labels i)) (constant_sep hc h.labels h.inj)
  obtain ⟨Q,hq,hV⟩ := c.cover v hv hc (he ▸ ho)
  subst v
  have hh : Q ∈ diagonalSet S V p q := mem_filter.mpr ⟨hq,he ▸ ho⟩
  exact ⟨Q,hh,R.carried h.toBranchFiber (h.integral P hp') (h.sep P hp')
    (h.integral Q hq) (h.sep Q hq) (hd P hp).intrinsic (hd Q hh).intrinsic⟩

theorem genus [CharZero k] [CharZero M] [IsAlgClosed k] :
    12 ≤ g ∧ (HasHamilton y → 15 ≤ g) := by
  obtain ⟨d,hb,hd⟩ := h.balance (h.free r hi)
  obtain ⟨ha,hc⟩ := hb.genus_bounds (h.orbits c r hi hd)
  exact ⟨ha,fun he => hc (fun P hp => (hd P hp).exclusion he)⟩

end FiberFamily
end Septic
