import Septic.ProfileAtPlace
import Septic.SignGenus

/-! Записка 45. Минимальный перечень сумм главных дивизоров,
необходимых для перехода к глобальным оценкам. -/
namespace Septic
open Finset
open scoped WithZero
variable {ι k M : Type} [Field k] [Field M] [Algebra k M]
    {S : Finset ι} {V : ι → Valuation M ℤᵐ⁰} {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ}

noncomputable def diagonalSet (S : Finset ι) (V : ι → Valuation M ℤᵐ⁰)
    (p q : M) : Finset ι := S.filter fun P => 0 < diagonalOrder (V P) p q

structure FiberSums (S : Finset ι) (V : ι → Valuation M ℤᵐ⁰)
    (y t : Label → M) (p q s : M) : Prop where
  scale : ∑ P ∈ S, placeOrder (V P) s = 0
  diff : ∑ P ∈ S, placeOrder (V P) (p-q) = 0
  left : ∀ i, ∑ P ∈ S, placeOrder (V P) (t i-p) = 0
  right : ∀ i, ∑ P ∈ S, placeOrder (V P) (t i-q) = 0
  sections : ∀ T, ∑ P ∈ S, placeOrder (V P) (tripleSection t (fiberVector y t q) T) = 0

def SevenRamification (S : Finset ι) (V : ι → Valuation M ℤᵐ⁰)
    (t : Label → M) (p : M) (g : ℕ) : Prop :=
  0 < mapDegree S V p →
    (∑ P ∈ S, ∑ i, (fiberMult (V P) p (t i)-1)) + 2 ≤ 2*g + 2*mapDegree S V p

theorem diag_sum {f : ι → ℤ} (hne : p ≠ q)
    (hz : ∀ P ∈ S, diagonalOrder (V P) p q = 0 → f P = 0) :
    ∑ P ∈ diagonalSet S V p q, f P = ∑ P ∈ S, f P := by
  apply sum_subset (filter_subset _ _)
  intro P hp hn
  have he : ¬ 0 < diagonalOrder (V P) p q :=
    fun h => hn (mem_filter.mpr ⟨hp,h⟩)
  exact hz P hp (le_antisymm (le_of_not_gt he) (diagonal_nonneg _ hne))

structure FiberFamily (D : IntermediateField k M) (S : Finset ι)
    (V : ι → Valuation M ℤᵐ⁰) (y t : Label → M) (p q s : M) (g : ℕ)
    : Prop extends BranchFiber y t p q s where
  constants : ∀ P ∈ S, ∀ a ∈ D, a ∈ (V P).valuationSubring
  labels : ∀ i, t i ∈ D
  positive : 0 < mapDegree S V p + mapDegree S V q
  sums : FiberSums S V y t p q s
  ram_p : SevenRamification S V t p g
  ram_q : SevenRamification S V t q g

namespace FiberFamily
variable (h : FiberFamily D S V y t p q s g)
include h

theorem integral : ∀ P ∈ S, ∀ i, V P (t i) ≤ 1 :=
  fun P hp i => h.constants P hp _ (h.labels i)

theorem sep : ∀ P ∈ S, SeparatedValues (V P) t :=
  fun P hp => constant_sep (h.constants P hp) h.labels h.inj

theorem height : 2 * vectorHeight S V (fiberVector y t q) =
      (mapDegree S V p : ℤ) + mapDegree S V q :=
  h.double_height h.integral h.sep h.sums.scale

theorem ramification :
    3 * vectorHeight S V (fiberVector y t q) -
    ∑ P ∈ diagonalSet S V p q, (oddCount (V P) t p : ℤ) ≤ 4*(g:ℤ)-4 := by
  have hh := h.hurwitz_bound h.sep
    ⟨fun i => fiber_degree (fun P hp => h.integral P hp i) (h.sums.left i),h.ram_p⟩
    ⟨fun i => fiber_degree (fun P hp => h.integral P hp i) (h.sums.right i),h.ram_q⟩ h.positive
  rw [diag_sum h.distinct (fun P hp he => by rw [h.odd_zero (h.sep P hp) he]; rfl),← Nat.cast_sum]
  have he := h.height
  omega

end FiberFamily
end Septic
