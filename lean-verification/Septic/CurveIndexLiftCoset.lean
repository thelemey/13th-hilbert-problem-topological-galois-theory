import Septic.CurveIndexLiftProducts

/-! Записка 04. §2, лемма 3. Сравнение подъёмов вдоль переходов между смежными классами. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {H : Subgroup G} {ρ : H →* (V ≃ₗ[k] V)}

noncomputable def cosetStep (g : G) (i : G ⧸ H) : H :=
  ⟨(g • i).out⁻¹ * (g*i.out),by
    rw [← QuotientGroup.eq,QuotientGroup.out_eq']
    exact (MulAction.Quotient.mk_smul_out H g i).symm⟩

theorem cosetStep_eq (g : G) (i : G ⧸ H) :
    (g • i).out * (cosetStep g i : G) = g * i.out := by
  exact mul_inv_cancel_left _ _

theorem cosetStep_mul (g h : G) (i : G ⧸ H) :
    cosetStep (g*h) i = cosetStep g (h • i) * cosetStep h i := by
  apply Subtype.ext
  rw [Subgroup.coe_mul]
  apply mul_left_cancel (a:=((g*h) • i).out)
  rw [cosetStep_eq,mul_smul,← mul_assoc,cosetStep_eq,mul_assoc,mul_assoc,cosetStep_eq]

theorem HasMultiplier.coset_ratio (ha : HasMultiplier A c) (hr : ∀ a : H, Represents A a (ρ a))
    (g : G) (i : G ⧸ H) : ∃ t : kˣ,
    ∀ v, A g (A i.out v) = (t : k) • A (g • i).out (ρ (cosetStep g i) v) := by
  have hh := ha.rep_mul (represents_self A (g • i).out) (hr (cosetStep g i))
  rw [cosetStep_eq] at hh
  exact (ha.rep_mul (represents_self A g) (represents_self A i.out)).compare hh

end Septic.CurveIndex
