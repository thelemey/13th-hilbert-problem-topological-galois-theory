import Septic.MonodromyFiber
import Septic.ThresholdFaithful
import Septic.MonodromyComposite

/-! Записка 53. §§10–11. Критерий постоянства и порог 136 без действия группы семи меток на одной компоненте. -/
namespace Septic.Monodromy
attribute [local instance 2000] Semiring.toModule
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable {ρ σ} {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    {d : Derivation k C C} {δ : Derivation k E E} {z : E} {J : Subgroup Γ}
variable {Y : Type} [Field Y] [Algebra k Y] {τ : Γ →* (Y ≃ₐ[k] Y)}
    {j : Y →ₐ[k] X} {N : IntermediateField k X} {n : ℕ}
open KaehlerDifferential Module
open scoped KaehlerDifferential
variable {s : C}

variable [CharZero k] [CharZero X] [IsAlgClosed k]
    (h : CurveField k C) (hr : algebraicClosure N X = ⊥)
    (hs : Transcendental k s) (hd : d s ≠ 0)

include h hr hd
omit [CharZero k] [IsAlgClosed k] in
theorem fiber_constant : D N X s.val = 0 ↔ C ≤ N := by
  constructor
  · intro he x hx
    have hu : IsAlgebraic N x := by
      apply algebraic_of_all_derivations
      intro q
      have hh : q s.val = 0 := by
        rw [← Derivation.liftKaehlerDifferential_comp_D,he,map_zero]
      have hb := differential_pull h hd C.val (⟨x,hx⟩ : C) (q.restrictScalars k)
      exact hb.trans ((congrArg (fun z => C.val (d (⟨x,hx⟩ : C) / d s) * z) hh).trans (mul_zero _))
    have hh := mem_algebraicClosure_iff.mpr hu
    rw [hr] at hh
    obtain ⟨b,hb⟩ := mem_bot.mp hh
    rw [← hb]
    exact b.property
  · intro hi
    exact (D N X).map_algebraMap (⟨s.val,hi s.property⟩ : N)

noncomputable def fiberDefect (N : IntermediateField k X) (σ : Γ →* (X ≃ₐ[k] X))
    (d : Derivation k C C) (s : C) (g : Γ) : ℕ :=
  2 * finrank k (LinearMap.range ((relative N).comp
    (forms d ((σ g).toAlgHom.comp C.val) s - forms d C.val s)))

variable {α : A7 →* (C ≃ₐ[k] C)} (ha : Function.Injective α)
include hs ha
omit [Finite Γ] in
theorem single_bound (hm : ¬ C ≤ N) (g : Γ) (hg : g ∉ fixes σ C) :
    136 ≤ fiberDefect N σ d s g := by
  have he : (σ g).toAlgHom.comp C.val ≠ C.val := by
    intro he
    exact hg (fun x hx => DFunLike.congr_fun he (⟨x,hx⟩ : C))
  have hv : D N X (C.val s) ≠ 0 := mt (fiber_constant h hr hd).mp hm
  have hh := Threshold.faithful h α ha
  exact fiber_136 h hd hv hs he (by omega)

omit [Finite Γ] in
theorem single_descent (hj : C ≤ below σ J)
    {r : Γ → ℕ} (ht : ∀ g, fiberDefect N σ d s g ≤ r g) :
    C ≤ N ⊓ below σ J ∨ C ≤ below σ J ⊓ below σ (low r 136) := by
  by_cases hm : C ≤ N
  · exact Or.inl (le_inf hm hj)
  right
  apply same_field σ hj
  intro g hg
  exact show g ∈ fixes σ C from by_contra
    (fun hh => hg.not_ge ((single_bound h hr hs hd ha hm g hh).trans (ht g)))

end Septic.Monodromy
