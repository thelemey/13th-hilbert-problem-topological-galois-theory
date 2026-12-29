import Septic.WildDifferent
import Septic.FrobeniusMatrixCriterion

/-! Записка 56. §2. Лемма 2 для конечных накрытий Галуа порядка 17ʳ. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [IsAlgClosed k]
    [CharP K 17] [CharP L 17] [FiniteDimensional K L] [IsGalois K L]
    (h : CurveField k K) (H : CurveField k L)
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable (σ : A7 →* (K ≃ₐ[k] K)) (τ : A7 →* (L ≃ₐ[k] L))
    (ht : ∀ g a, τ g (algebraMap K L a) = algebraMap K L (σ g a))

omit [CharP K 17] [CharP L 17] [IsAlgClosed k] [FiniteDimensional K L] [IsGalois K L] in
include ht in
theorem natural (g : A7) (η : Ω[K⁄k]) :
    Monodromy.push (inclusion k K L) (Monodromy.action (σ g) η) =
      Monodromy.action (τ g) (Monodromy.push (inclusion k K L) η) := by
  let i := inclusion k K L
  have he : i.comp (σ g).toAlgHom = (τ g).toAlgHom.comp i := AlgHom.ext fun a => (ht g a).symm
  change ((Monodromy.push i).comp (Monodromy.push (σ g).toAlgHom)) η =
    ((Monodromy.push (τ g).toAlgHom).comp (Monodromy.push i)) η
  rw [Monodromy.push_comp,Monodromy.push_comp,he]

include h H ht

theorem descend_system (hs : SmallDifferent k K L)
    {w : Forms k L} (hw : System τ w)
    (hf : ∀ u i j, Monodromy.action (deck k K L u) (w i j) = w i j) :
    ∃ y : Forms k K, System σ y ∧ ∀ i j, Monodromy.push (inclusion k K L) (y i j) = w i j := by
  choose y hy _ using fun i j => meromorphic_descent h H (ω:=w i j) (fun u => hf u i j)
  have he (i j) : Exact (y i j) :=
    (exact_reflect h H).mp (by rw [hy];exact hw.exactForm i j)
  refine ⟨y,⟨fun i => ?_,fun i j => ?_,fun i => ?_,fun g i j => ?_,fun i j => ?_,he⟩,hy⟩
  · apply push_injective h H
    rw [hy,hw.diag,map_zero]
  · apply push_injective h H
    rw [hy,map_neg,hy,hw.skew]
  · apply push_injective h H
    simp only [map_sum,hy,hw.rows,map_zero]
  · apply push_injective h H
    rw [natural σ τ ht,hy,hy,hw.equiv]
  apply descend_regular h H hs _ (he i j)
  rw [hy]
  exact hw.regular i j

theorem wild_descent {r : ℕ} (hr : finrank K L = 17^r)
    (hc : ∀ g u, Commute (τ g) (deck k K L u)) (hs : SmallDifferent k K L)
    (hv : Vanishes σ) : Vanishes τ := by
  letI := (algebraMap k K).charP (algebraMap k K).injective 17
  have hg : IsPGroup 17 (L ≃ₐ[K] L) :=
    IsPGroup.of_card ((IsGalois.card_aut_eq_finrank K L).trans hr)
  by_contra hn
  obtain ⟨w,hw,hnw,hf⟩ := fixed_system τ H (deck k K L) hg hc hn
  obtain ⟨y,hy,he⟩ := descend_system h H σ τ ht hs hw hf
  apply hnw
  funext i j
  rw [← he,hv y hy,Pi.zero_apply,Pi.zero_apply,map_zero]
  rfl

theorem lemma_two {r : ℕ} (hr : finrank K L = 17^r)
    (hc : ∀ g u, Commute (τ g) (deck k K L u)) (hs : SmallDifferent k K L)
    (hv : invariantSpace h σ = ⊥) : invariantSpace H τ = ⊥ :=
  (invariant_vanishes H τ).mpr (wild_descent h H σ τ ht hr hc hs ((invariant_vanishes h σ).mp hv))

end Septic.Wild
