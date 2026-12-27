import Septic.TraceExtension

/-! Записка 45. След целой на всём слое функции цел в каждой
точке слоя. Для нулевого вычета верно то же самое. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {S : Finset (Valuation M ℤᵐ⁰)} {x : M}
    {v : Valuation M ℤᵐ⁰}
    {K : IntermediateField F M} {a : M}

noncomputable def localTrace (K : IntermediateField F M) (a : M) : M :=
  algebraMap K M (Algebra.trace K M a)

variable [CharZero M] [FiniteDimensional K M]

theorem local_trace_sum (K : IntermediateField F M) [FiniteDimensional K M] (a : M) :
    algebraMap M (AlgebraicClosure M) (localTrace K a) =
      ∑ σ : M →ₐ[K] AlgebraicClosure M, σ a :=
  trace_eq_sum_embeddings (K := ↥K) (L := M) (x := a) (AlgebraicClosure M)

variable (h : CurveField F M) (hv : CurvePlace F v) (hx : Transcendental F x)
    (hm : x ∈ K) (hl : v x < 1)
include h hv hx hm hl

theorem CurveField.trace_integral (ha : ∀ w, CurvePlace F w → w x < 1 → w a ≤ 1) :
    v (localTrace K a) ≤ 1 := by
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap M (AlgebraicClosure M))
  apply hV.reflect
  change V.valuation (algebraMap M (AlgebraicClosure M) (localTrace K a)) ≤ 1
  rw [local_trace_sum]
  apply V.valuation.map_sum_le
  intro σ _
  obtain ⟨w,hw,ho,hs⟩ := h.conjugate_place hv hV hx hm hl σ (fun _ => rfl)
  exact ho.integral a (ha w hw hs)

theorem CurveField.trace_small (ha : ∀ w, CurvePlace F w → w x < 1 → w a < 1) :
    v (localTrace K a) < 1 := by
  obtain ⟨V,hV⟩ := extend_curve_place v (algebraMap M (AlgebraicClosure M))
  apply hV.reflect_lt
  change V.valuation (algebraMap M (AlgebraicClosure M) (localTrace K a)) < 1
  rw [local_trace_sum]
  apply V.valuation.map_sum_lt one_ne_zero
  intro σ _
  obtain ⟨w,hw,ho,hs⟩ := h.conjugate_place hv hV hx hm hl σ (fun _ => rfl)
  exact ho.small a (ha w hw hs)

end Septic
