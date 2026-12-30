import Septic.QuarticMotionInitialForm
import Septic.QuarticMotionCotangent

/-! Записка 62. §8. Рациональная точка алгебры, заданная вычетами её образующих. -/
namespace Septic.QuarticMotion
open IntermediateField
open scoped Classical
variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M}
    {ρ : K →+* Resid V} {h x y : M} {s : Set M} {a b : K} {n m : ℤ}

theorem point_specialization (hb : ∀ a : K, Reduces V (algebraMap K M a) (ρ a))
    (hs : ∀ x ∈ s, ∃ t, Reduces V x (ρ t)) :
    ∃ e : Algebra.adjoin K s →ₐ[K] K, ∀ x : Algebra.adjoin K s, Reduces V (x : M) (ρ (e x)) := by
  let A := Algebra.adjoin K s
  have hh (x : A) : ∃ t, Reduces V (x : M) (ρ t) := by
    obtain ⟨x,hx⟩ := x
    change ∃ t, Reduces V x (ρ t)
    induction hx using Algebra.adjoin_induction with
    | mem a ha => exact hs a ha
    | algebraMap a => exact ⟨a,hb a⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,by rw [map_add]; exact hu.add hv⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u*v,by rw [map_mul]; exact hu.mul hv⟩
  choose f hf using hh
  let e : A →ₐ[K] K := {
    toFun := f
    map_zero' := ρ.injective ((hf 0).unique (by rw [map_zero];exact Reduces.zero V))
    map_one' := ρ.injective ((hf 1).unique (by rw [map_one];exact Reduces.one V))
    map_add' := fun x y => ρ.injective ((hf (x+y)).unique (by
      rw [map_add];exact (hf x).add (hf y)))
    map_mul' := fun x y => ρ.injective ((hf (x*y)).unique (by
      rw [map_mul];exact (hf x).mul (hf y)))
    commutes' := fun t => ρ.injective ((hf _).unique (hb t)) }
  exact ⟨e,hf⟩

theorem point_vanish {e : Algebra.adjoin K s →ₐ[K] K} {D : Algebra.adjoin K s →ₗ[K] K}
    (hd : AtPoint e D) (hs : ∀ x : Algebra.adjoin K s, (x : M) ∈ s → D x = 0)
    (x : Algebra.adjoin K s) : D x = 0 := by
  obtain ⟨x,hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs _ hx
  | algebraMap a => exact hd.constant a
  | add a b ha hb h₁ h₂ =>
    change D (⟨a,ha⟩ + ⟨b,hb⟩) = 0
    rw [map_add,h₁,h₂,add_zero]
  | mul a b ha hb h₁ h₂ =>
    change D (⟨a,ha⟩ * ⟨b,hb⟩) = 0
    rw [hd,h₁,h₂,mul_zero,mul_zero,add_zero]

end Septic.QuarticMotion
