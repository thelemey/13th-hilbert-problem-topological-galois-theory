import Septic.HasseResidueAvoid
import Mathlib.RingTheory.Trace.Basic

/-! Записка 55. §6. Выделение одного вложения среди всех сопряжений при помощи двух координат и элемента с простым остатком. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A k Ω : Type} [Field A] [Field k] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} [Algebra k (Resid V)]
open Finset
open scoped Classical
variable {L : Type} [Field L] [Algebra A L] [FiniteDimensional A L]
    (j : L →ₐ[A] Ω) {x y z w : L} {r : Resid V}

def Isolates (V : ValuationSubring Ω) (j : L →ₐ[A] Ω) (z : L) : Prop :=
  z ≠ 0 ∧ ∀ σ : L →ₐ[A] Ω, σ ≠ j → Reduces V (j z / σ z) 0

theorem isolate [Infinite k] (hl : BaseLifts A k V)
    (hx : Reduces V (j x) 0) (hy : Reduces V (j y) 0)
    (hh : ∀ σ : L →ₐ[A] Ω, Reduces V (σ x) 0 → Reduces V (σ y) 0 → σ = j) :
    ∃ z, Isolates V j z := by
  by_cases hn : ∃ σ : L →ₐ[A] Ω, σ ≠ j
  · let T := {σ : L →ₐ[A] Ω // σ ≠ j}
    obtain ⟨d,r,hd,he⟩ := hl.avoid (fun σ : T => σ.val x) (fun σ : T => σ.val y)
      (fun σ h => σ.property (hh σ.val h.1 h.2))
    let z := x + algebraMap A L d * y
    have hz (σ : L →ₐ[A] Ω) (hσ : σ ≠ j) : ¬ Reduces V (σ z) 0 := by
      rw [show σ z = σ x + algebraMap A Ω d * σ y by simp [z]]
      exact he ⟨σ,hσ⟩
    have hv : Reduces V (j z) 0 := by
      simpa [z] using hx.add (hd.mul hy)
    refine ⟨z,?_,?_⟩
    · obtain ⟨σ,hσ⟩ := hn
      intro h
      exact hz σ hσ (by rw [h,map_zero];exact Reduces.zero V)
    intro σ hσ
    obtain ⟨u,hu⟩ := inverse_integral (hz σ hσ)
    simpa only [div_eq_mul_inv,zero_mul] using hv.mul hu
  exact ⟨1,one_ne_zero,fun σ hσ => (hn ⟨σ,hσ⟩).elim⟩

theorem shift_bounded [Infinite k] (hl : BaseLifts A k V) (w : L) :
    ∃ (d : A) (s : k), Reduces V (algebraMap A Ω d) (algebraMap k (Resid V) s) ∧
      ∀ σ : L →ₐ[A] Ω, ¬ Reduces V (σ (w + algebraMap A L d)) 0 := by
  obtain ⟨d,s,hd,he⟩ := hl.avoid (fun σ : L →ₐ[A] Ω => σ w) (fun _ => 1)
    (fun _ h => zero_ne_one (h.2.unique (Reduces.one V)))
  refine ⟨d,s,hd,fun σ => ?_⟩
  simpa only [map_add,AlgHom.commutes,mul_one] using he σ

end Septic.HasseWitt
