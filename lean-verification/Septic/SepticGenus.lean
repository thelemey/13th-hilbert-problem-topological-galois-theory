import Septic.FunctionGenus
import Septic.SepticGaps

/-! Записка 45. Род геометрического слоя через число лакун
в произвольном месте. Обе границы без дополнительных предпосылок. -/
namespace Septic
open IntermediateField

theorem geometric_genus {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field M] [Field Ω] [Algebra k M] [Algebra k Ω] [IsAlgClosed Ω] [CharZero Ω]
    (j : M →ₐ[k] Ω) {y : Label → M}
    (r : Realizes k y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k M).FG) (ht : Algebra.trdeg k M = 3)
    (hu : Algebra.trdeg k Ω = 3) (hr : crossRank k y = 3)
    (hz : crossRank k (fun i => y i ^ 2) = 2) :
    let g := gapGenus (fiberBase k (fiberEmbedding j y ∘ y)) (geometricFiber j y)
    12 ≤ g ∧ (HasHamilton y → 15 ≤ g) := by
  letI : IsAlgClosed (fiberBase k (fiberEmbedding j y ∘ y)) := geometric_closed j y
  exact (geometric_curve j y hf ht hu hz).genus_estimates
    (geometric_bounds j r hi hf ht hu hr hz)

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [CharZero E] [CharZero k] [IsAlgClosed k]
    [CharZero M]

theorem septic_genus [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {y : Label → M} (hy : PermutesSeven ρ y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hr : crossRank k y = 3) (hz : crossRank k (fun i => y i ^ 2) = 2) :
    let g := gapGenus (signsConstants k y) (signsCurve k y)
    12 ≤ g ∧ (HasHamilton y → 15 ≤ g) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hu : Algebra.trdeg k (AlgebraicClosure M) = 3 := by
    rw [← trdeg_add_eq k M,trdeg_eq_zero (R := M),add_zero,hm]
  letI : IsAlgClosed (signsConstants k y) := geometric_closed (signsMap k M) y
  have h : CurveField (signsConstants k y) (signsCurve k y) :=
    geometric_curve (signsMap k M) y (fg_finite_extension hf) hm hu hz
  exact h.genus_estimates (septic_signs ρ hy hi hf ht hr hz)

end Septic
