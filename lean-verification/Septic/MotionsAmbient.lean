import Septic.MotionsInjective
import Septic.SurfaceBase

/-! Записка 61. §5. Общая точка на прямой и алгебраичность окружающего поля над каждым непостоянным параметром. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem curve_variable (M : Type) [Field M] [CharZero M] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra M Ω) (_ : IsAlgClosed Ω) (z : Ω),
      Transcendental M z ∧ Algebra.trdeg M Ω = 1 := by
  obtain ⟨L,_,_,_,_,x,hx⟩ := variable_exists M
  let K := M⟮x⟯
  let Ω := AlgebraicClosure K
  let u := AdjoinSimple.gen M x
  have ht : Transcendental M u := fun h => hx (h.algHom K.val)
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,algebraMap K Ω u,
    (transcendental_algebraMap_iff (algebraMap K Ω).injective).mpr ht,?_⟩
  rw [← trdeg_add_eq M K (A:=Ω),trdeg_eq_zero (R:=K),add_zero,trdeg_singleton hx]

theorem over_parameter (ht : Transcendental M t) (hd : Algebra.trdeg M Ω = 1) :
    Algebra.IsAlgebraic M⟮t⟯ Ω := by
  have hb : IsTranscendenceBasis M ![t] :=
    (algebraicIndependent_iff_transcendental.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [hd])
  have he := hb.isAlgebraic_field
  have hs : Set.range ![t] = {t} := by ext a; simp [eq_comm]
  rwa [hs] at he

end Septic.Motions
