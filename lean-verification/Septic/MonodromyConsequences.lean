import Septic.MonodromyBase
import Septic.MonodromyFormRank
import Septic.MonodromyDescent
import Septic.MonodromyComparison

/-! Записка 53. Полевые выводы из верхней оценки ранга на регулярных формах. Накрытия задаются подгруппами конечной группы Γ. -/
namespace Septic.Monodromy
attribute [local instance 2000] Semiring.toModule
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable {ρ σ} {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    {d : Derivation k C C} {δ : Derivation k E E} {z : E} {J : Subgroup Γ}

noncomputable def formDefect (σ : Γ →* (X ≃ₐ[k] X)) (π : A7 ≃* (C ≃ₐ[E] C))
    (d : Derivation k C C) (z : E) (g : Γ) : ℕ :=
  twiceRank C.val ((σ g).toAlgHom.comp C.val) π d z

variable [CharZero k] [CharZero X] [IsAlgClosed k] [IsGalois E C]
    (h : FaithfulCurve ρ C) (ha : Adapted d δ z) (hj : C ≤ below σ J)
    (hc : ∀ g t x, ρ g (σ t x) = σ t (ρ g x)) {r : Γ → ℕ}
    (hr : ∀ t, formDefect σ π d z t ≤ r t)
include h ha hj hc hr

theorem descend_272 (hf : (⊤ : IntermediateField k X).FG) :
    ∃ B, FaithfulCurve ρ B ∧ B ≤ below σ J ⊓ below σ (low r 272) := by
  apply change_curve ρ σ h hf hj hc
  intro g hg
  by_contra hn
  exact hg.not_ge ((twiceRank_closure π h.curve ha hn).trans (hr g))

variable (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
include hp

omit [Finite Γ] in
theorem descend_exact {n : ℕ} (ht : n ≤ 270 ∨ (n ≤ 272 ∧ gapGenus k C < 271)) :
    C ≤ below σ J ⊓ below σ (low r n) := by
  apply same_field σ hj
  intro g hg
  have he : C.val = (σ g).toAlgHom.comp C.val := by
    by_contra hn
    exact hg.not_ge ((twiceRank_move π h.curve ha (compatible_conjugate hp hc g) hn ht).trans (hr g))
  intro a ha'
  exact (DFunLike.congr_fun he (⟨a,ha'⟩ : C)).symm

omit ha hr [IsGalois E C] hp in
theorem geometric_descent (hf : (⊤ : IntermediateField k X).FG) :
    ∃ (E : IntermediateField k C) (π : A7 ≃* (C ≃ₐ[E] C))
      (d : Derivation k C C) (δ : Derivation k E E) (z : E),
      IsGalois E C ∧ (∀ g (x : C), (π g x).val = ρ g x.val) ∧ Adapted d δ z ∧
      136 ≤ Module.finrank k (nt π d) ∧
      (∃ B, FaithfulCurve ρ B ∧ B ≤ below σ J ⊓ below σ (low (formDefect σ π d z) 272)) ∧
      C ≤ below σ J ⊓ below σ (low (formDefect σ π d z) 270) ∧
      (gapGenus k C < 271 → C ≤ below σ J ⊓ below σ (low (formDefect σ π d z) 272)) := by
  obtain ⟨E,π,hg,hp⟩ := h.group
  obtain ⟨d,δ,z,ha,_,hl⟩ := nt_exists π h.curve
  have he (t : Γ) : formDefect σ π d z t ≤ formDefect σ π d z t := le_rfl
  exact ⟨E,π,d,δ,z,hg,hp,ha,hl,descend_272 h ha hj hc he hf,
    descend_exact h ha hj hc he hp (.inl le_rfl),
    fun hh => descend_exact h ha hj hc he hp (.inr ⟨le_rfl,hh⟩)⟩

end Septic.Monodromy

/-! Записка 53. Условная форма рангового спуска. Место сравнения с когомологиями задано явной линейной картой. -/
namespace Septic.Monodromy
attribute [local instance 2000] Semiring.toModule
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
variable {ρ σ} {E : IntermediateField k C} {π : A7 ≃* (C ≃ₐ[E] C)}
    {d : Derivation k C C} {δ : Derivation k E E} {z : E} {J : Subgroup Γ}
variable {H V : Type} [Group H] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ : Γ →* H} {T : H →* (V ≃ₗ[k] V)}

def Compares (σ : Γ →* (X ≃ₐ[k] X)) (π : A7 ≃* (C ≃ₐ[E] C))
    (d : Derivation k C C) (z : E) (φ : Γ →* H) (T : H →* (V ≃ₗ[k] V)) : Prop :=
  ∀ r : Γ, HasComparison T (φ r) C.val ((σ r).toAlgHom.comp C.val) π d z

variable [CharZero k] [CharZero X] [IsAlgClosed k] [IsGalois E C]
    (h : FaithfulCurve ρ C) (ha : Adapted d δ z) (hj : C ≤ below σ J)
    (hc : ∀ g t x, ρ g (σ t x) = σ t (ρ g x)) (hφ : Function.Surjective φ)
    (ht : Compares σ π d z φ T)
include h ha ht

omit [CharZero k] [Finite Γ] [IsGalois E C] in
theorem Compares.estimate (r : Γ) : formDefect σ π d z r ≤ defect T (φ r) := by
  exact twiceRank_le π h.curve ha (ht r)

include hj hc hφ

theorem Compares.replacement (hf : (⊤ : IntermediateField k X).FG) :
    ∃ B, FaithfulCurve ρ B ∧ B ≤ below σ J ⊓ below σ ((low (defect T) 272).comap φ) := by
  rw [low_preimage φ hφ _ (defect_one T) (by decide : 0 < 272)]
  exact descend_272 h ha hj hc (Compares.estimate h ha ht) hf

omit [Finite Γ] in
theorem Compares.original (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    {n : ℕ} (hn : n = 270 ∨ (n = 272 ∧ gapGenus k C < 271)) :
    C ≤ below σ J ⊓ below σ ((low (defect T) n).comap φ) := by
  rw [low_preimage φ hφ _ (defect_one T) (by omega : 0 < n)]
  exact descend_exact h ha hj hc (Compares.estimate h ha ht) hp (by omega)

end Septic.Monodromy
