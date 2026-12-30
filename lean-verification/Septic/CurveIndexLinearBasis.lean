import Septic.CurveIndexLinearCovariance

/-! Записка 04. §7, лемма 4. Спуск линейных форм по свободной орбите. -/
namespace Septic.CurveIndex
open Finset Matrix Polynomial
open scoped Classical Matrix
variable {k E G I : Type} [Field k] [Field E] [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] [Algebra k E] {σ : G →* (E ≃ₐ[k] E)}
    {R : G →* Matrix I I k} {u : E}

theorem linear_basis [Infinite k] (hi : Function.Injective (fun g => σ g u))
    (R : G →* Matrix I I k) :
    ∃ V : Matrix I I E, IsUnit V.det ∧
      ∀ s i j, σ s (V i j) = ∑ l, V i l * algebraMap k E (R s l j) := by
  let p := (polyFrame σ R u).det
  have hh : ∃ c : k, p.eval (algebraMap k E c) ≠ 0 := by
    by_contra! h
    apply frame_polynomial_ne hi R
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap k E).injective).mono ?_
    rintro _ ⟨c,rfl⟩
    exact (h c).trans Polynomial.eval_zero.symm
  obtain ⟨c,hc⟩ := hh
  refine ⟨_,isUnit_iff_ne_zero.mpr ?_,row_covariant σ R u c⟩
  rw [evalFrame,← RingHom.map_det]
  exact hc

end Septic.CurveIndex
