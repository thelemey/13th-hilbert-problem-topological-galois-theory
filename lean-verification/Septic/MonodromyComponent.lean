import Septic.MonodromySingle
import Septic.MonodromyFields

/-! Записка 53. §§10–11. Формула (8) над одной компонентой для относительных форм и для представления с заданным сравнением. -/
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
variable {τN : Γ →* (N ≃ₐ[k] N)} {H V : Type} [Group H] [AddCommGroup V] [Module k V]
    {φ : Γ →* H} {T : H →* (V ≃ₗ[k] V)} {α : A7 →* (C ≃ₐ[k] C)}

omit [Finite Γ] in
theorem relative_bound {W Z U : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup Z] [Module k Z] [AddCommGroup U] [Module k U] [FiniteDimensional k V]
    {A B : W →ₗ[k] Z} {g : H} (q : Z →ₗ[k] U)
    (c : Comparison T g (q.comp A) (q.comp B)) :
    2 * finrank k (LinearMap.range (q.comp (B-A))) ≤ defect T g := by
  have he : LinearMap.range (q.comp (B-A)) = LinearMap.range (q.comp A - q.comp B) := by
    ext x
    constructor <;> rintro ⟨y,rfl⟩ <;> refine ⟨-y,?_⟩ <;>
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_neg] <;> abel
  rw [he]
  exact c.bound

omit [Finite Γ] in
theorem component_base (he : ∀ g a, σ g (N.val a) = N.val (τN g a)) (J : Subgroup Γ) :
    N ⊓ below σ J = (below τN J).map N.val := by
  apply le_antisymm
  · intro x hx
    let a : N := ⟨x,hx.1⟩
    refine ⟨a,(mem_fixedField_iff _ _).mpr ?_,rfl⟩
    rintro _ ⟨g,hg,rfl⟩
    apply N.val.injective
    change N.val (τN g a) = N.val a
    rw [← he]
    exact (le_below σ (H:=J)).mp le_rfl hg x hx.2
  · rintro _ ⟨a,ha,rfl⟩
    refine ⟨a.property,(mem_fixedField_iff _ _).mpr ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact (he _ _).trans (congrArg N.val ((le_below τN (H:=J)).mp le_rfl hg a ha))

variable [CharZero k] [CharZero X] [IsAlgClosed k]
    (h : CurveField k C) (hr : algebraicClosure N X = ⊥)
    (ha : Function.Injective α) (hj : C ≤ below σ J)
    (hi : Function.Injective τN) (he : ∀ g a, σ g (N.val a) = N.val (τN g a))
include h hr ha hj hi he

theorem component_descent :
    C ≤ (below τN J).map N.val ∨
    ∃ (d : Derivation k C C) (s : C), Transcendental k s ∧ d s = 1 ∧
      C ≤ below σ ⊤ ⊔ (below τN J ⊓ below τN (low (fiberDefect N σ d s) 136)).map N.val := by
  obtain ⟨d,s,hs,hd,_⟩ := h.normalized_forms
  have hh (g) : fiberDefect N σ d s g ≤ fiberDefect N σ d s g := le_rfl
  rcases single_descent h hr hs (hd.trans_ne one_ne_zero) ha hj hh with h₁|h₂
  · exact Or.inl (by rw [← component_base he];exact h₁)
  · exact Or.inr ⟨d,s,hs,hd,by rw [← intersection_composite hi he];exact h₂⟩

def FiberCompares (N : IntermediateField k X) (σ : Γ →* (X ≃ₐ[k] X))
    (d : Derivation k C C) (s : C) (φ : Γ →* H) (T : H →* (V ≃ₗ[k] V)) : Prop :=
  ∀ r : Γ, Nonempty (Comparison T (φ r)
    ((relative N).comp (forms d C.val s))
    ((relative N).comp (forms d ((σ r).toAlgHom.comp C.val) s)))

variable [FiniteDimensional k V] (hs : Transcendental k s) (hd : d s ≠ 0)
    (hφ : Function.Surjective φ) (ht : FiberCompares N σ d s φ T)
include hd ht

omit hr ha hj hi he [Finite Γ] [CharZero k] in
theorem FiberCompares.estimate (g : Γ) : fiberDefect N σ d s g ≤ defect T (φ g) := by
  have hd' : d ≠ 0 := fun hh => hd (by rw [hh];rfl)
  letI := (h.regular_dimension hd').1
  obtain ⟨c⟩ := ht g
  unfold fiberDefect
  exact relative_bound (relative N) c

include hs hφ

theorem FiberCompares.intersection :
    C ≤ (below τN J).map N.val ∨
    C ≤ below σ ⊤ ⊔ (below τN J ⊓ cut τN φ T 136).map N.val := by
  unfold cut
  rw [← component_base he,← intersection_composite hi he,
    low_preimage φ hφ _ (defect_one T) (by decide : 0 < 136)]
  exact single_descent h hr hs hd ha hj (FiberCompares.estimate h hd ht)

end Septic.Monodromy
