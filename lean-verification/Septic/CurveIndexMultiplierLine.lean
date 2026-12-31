import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement

/-! Записка 04. §2, лемма 3. Циклическая подгруппа фиксирует прямую в любом проективном действии. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}

def HasMultiplier (A : G → V ≃ₗ[k] V) (c : G → G → kˣ) : Prop :=
  ∀ g h v, A g (A h v) = (c g h : k) • A (g*h) v

def MultiplierKilled (c : G → G → kˣ) (m : ℕ) : Prop :=
  ∃ a : G → kˣ, ∀ g h, a g * a h = c g h ^ m * a (g*h)

omit [Group G] in
theorem multiplier_line [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (A : G → V ≃ₗ[k] V) (h : G) : ∃ v : V, v ≠ 0 ∧ ∃ t : kˣ, A h v = (t : k) • v := by
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (A h).toLinearMap
  obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
  have he : A h v = μ • v := hv.apply_eq_smul
  have hn : μ ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hv.2 ((A h).map_eq_zero_iff.mp he)
  exact ⟨v,hv.2,Units.mk0 μ hn,he⟩

theorem HasMultiplier.powers (ha : HasMultiplier A c) (he : A h v = (t : k) • v)
    (g : G) (n : ℕ) : ∃ r : kˣ, A (g*h^n) v = (r : k) • A g v := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(c (g*h^n) h)⁻¹ * (t*r),?_⟩
    rw [pow_succ,← mul_assoc,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← hr,
      ← map_smul,← he,ha,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem HasMultiplier.cosets [Finite G] (ha : HasMultiplier A c) (he : A h v = (t : k) • v)
    (g : G) (x : G ⧸ Subgroup.zpowers h) :
    ∃ r : kˣ, A g (A x.out v) = (r : k) • A (g • x).out v := by
  obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers h) (g*x.out)
  rw [show (QuotientGroup.mk (g*x.out) : G ⧸ Subgroup.zpowers h) = g • x from
    MulAction.Quotient.mk_smul_out (Subgroup.zpowers h) g x] at hu
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr u.property
  obtain ⟨r,hr⟩ := ha.powers he (g*x.out) n
  refine ⟨c g x.out * r⁻¹,?_⟩
  rw [hu,← hn,hr,ha,smul_smul,← Units.val_mul,inv_mul_cancel_right]

end Septic.CurveIndex
