import Septic.CurveIndexMultiplierGcd

/-! Записка 04. §2, лемма 3. Снятие скалярного множителя и обратная импликация. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}

def Linearizes (A : G → V ≃ₗ[k] V) : Prop :=
  ∃ (ρ : G →* (V ≃ₗ[k] V)) (a : G → kˣ), ∀ g v, A g v = (a g : k) • ρ g v

theorem HasMultiplier.lift (ha : HasMultiplier A c) (h : MultiplierKilled c 1) :
    Linearizes A := by
  obtain ⟨a,he⟩ := h
  simp only [pow_one] at he
  let R (g : G) := (A g).trans (LinearEquiv.smulOfUnit (a g)⁻¹)
  have hr (g : G) (v : V) : A g v = (a g : k) • R g v := by
    change A g v = (a g : k) • (↑(a g)⁻¹ : k) • A g v
    rw [smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]
  have hm (g s : G) : R (g*s) = R g * R s := by
    apply LinearEquiv.ext
    intro v
    have hu := ha g s v
    rw [hr s,map_smul,hr g,hr (g*s),smul_smul,smul_smul,mul_comm (a s : k),
      ← Units.val_mul,he,Units.val_mul] at hu
    exact (smul_right_injective V (mul_ne_zero (c g s).ne_zero (a (g*s)).ne_zero) hu.symm)
  exact ⟨MonoidHom.mk' R hm,a,hr⟩

theorem HasMultiplier.lift_iff [Nontrivial V] (ha : HasMultiplier A c) :
    Linearizes A ↔ MultiplierKilled c 1 := by
  refine ⟨?_,ha.lift⟩
  rintro ⟨R,a,hr⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  refine ⟨a,fun g s => ?_⟩
  have he := ha g s v
  rw [hr s,map_smul,hr g,hr (g*s),map_mul,smul_smul,smul_smul] at he
  apply Units.ext
  rw [pow_one,Units.val_mul,Units.val_mul,mul_comm (a g : k)]
  exact smul_left_injective k (show (R g * R s) v ≠ 0 from
    fun h => hv ((R g * R s).map_eq_zero_iff.mp h)) he

end Septic.CurveIndex
