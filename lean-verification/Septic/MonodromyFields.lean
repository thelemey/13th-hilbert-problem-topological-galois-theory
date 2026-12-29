import Septic.MonodromyConsequences
import Septic.MonodromyComposite

/-! Записка 53. §§5, 9. Формулы с полем пересечения и точечным стабилизатором при заданном сравнении с представлением. -/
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
variable {H V : Type} [Group H] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {φ : Γ →* H} {T : H →* (V ≃ₗ[k] V)}

def cut (τ : Γ →* (Y ≃ₐ[k] Y)) (φ : Γ →* H) (T : H →* (V ≃ₗ[k] V)) (n : ℕ) :=
  below τ ((low (defect T) n).comap φ)

omit [Finite Γ] [FiniteDimensional k V] in
theorem cut_anti (τ : Γ →* (Y ≃ₐ[k] Y)) (φ : Γ →* H) (T : H →* (V ≃ₗ[k] V))
    {m n : ℕ} (hm : m ≤ n) : cut τ φ T n ≤ cut τ φ T m := by
  apply (le_below τ).mpr
  exact (Subgroup.comap_mono (low_mono _ hm)).trans ((le_below τ).mp le_rfl)

variable [CharZero k] [CharZero X] [IsAlgClosed k] [IsGalois E C]
    (h : FaithfulCurve ρ C) (ha : Adapted d δ z) (hj : C ≤ below σ J)
    (hc : ∀ g t x, ρ g (σ t x) = σ t (ρ g x)) (hφ : Function.Surjective φ)
    (ht : Compares σ π d z φ T)
    (hi : Function.Injective τ) (he : ∀ g y, σ g (j y) = j (τ g y))
include h ha hj hc hφ ht hi he

theorem Compares.intersection (hf : (⊤ : IntermediateField k X).FG) :
    ∃ B, FaithfulCurve ρ B ∧ B ≤ below σ ⊤ ⊔ (below τ J ⊓ cut τ φ T 272).map j := by
  unfold cut
  rw [← intersection_composite hi he]
  exact Compares.replacement h ha hj hc hφ ht hf

theorem Compares.map_intersection (hp : ∀ g (x : C), (π g x).val = ρ g x.val)
    (hn : n = 270 ∨ (n = 272 ∧ gapGenus k C < 271)) :
    below τ (fixes σ C) ≤ below τ J ⊓ cut τ φ T n ∧
    C ≤ below σ ⊤ ⊔ (below τ (fixes σ C)).map j ∧
    C ≤ below σ ⊤ ⊔ (below τ J ⊓ cut τ φ T n).map j := by
  have hh := Compares.original h ha hj hc hφ ht hp hn
  unfold cut
  rw [← intersection_composite hi he,← composite hi he,← below_sup τ]
  refine ⟨?_,(le_below σ).mpr le_rfl,hh⟩
  apply (le_below τ).mpr
  rw [fixes_below hi]
  rw [← below_sup] at hh
  exact (le_below σ).mp hh

theorem Compares.no_curve (hf : (⊤ : IntermediateField k X).FG)
    (ha' : below τ J ⊓ cut τ φ T 272 = below τ ⊤)
    (hn : ∀ B, FaithfulCurve ρ B → ¬ B ≤ below σ ⊤) : False := by
  obtain ⟨B,hB,hb⟩ := Compares.intersection h ha hj hc hφ ht hi he hf
  rw [ha',← composite hi he] at hb
  exact hn B hB hb

end Septic.Monodromy
