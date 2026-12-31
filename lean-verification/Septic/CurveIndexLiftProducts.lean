import Septic.CurveIndexMultiplierLift

/-! Записка 04. §2, лемма 3. Согласование проективных представителей с умножением в подгруппах. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}

def Represents (A : G → V ≃ₗ[k] V) (g : G) (S : V ≃ₗ[k] V) : Prop :=
  ∃ t : kˣ, ∀ v, A g v = (t : k) • S v

omit [Group G] in
theorem represents_self (A : G → V ≃ₗ[k] V) (g : G) : Represents A g (A g) :=
  ⟨1,by simp⟩

theorem HasMultiplier.rep_one (ha : HasMultiplier A c) : Represents A 1 1 := by
  refine ⟨c 1 1, fun v => ?_⟩
  obtain ⟨w,rfl⟩ := (A 1).surjective v
  simpa using ha 1 1 w

theorem HasMultiplier.rep_mul (ha : HasMultiplier A c) (hg : Represents A g S)
    (hh : Represents A h T) : Represents A (g*h) (S*T) := by
  obtain ⟨a,h₁⟩ := hg
  obtain ⟨b,h₂⟩ := hh
  refine ⟨(c g h)⁻¹ * (b*a),fun v => ?_⟩
  change _ = _ • S (T v)
  rw [Units.val_mul,Units.val_mul,mul_smul,mul_smul,← h₁,← map_smul,← h₂,ha,
    smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem HasMultiplier.rep_pow (ha : HasMultiplier A c) (hg : Represents A g S) (i : ℕ) :
    Represents A (g^i) (S^i) := by
  induction i with
  | zero => simpa only [pow_zero] using ha.rep_one
  | succ i ih => rw [pow_succ,pow_succ];exact ha.rep_mul ih hg

omit [Group G] in
theorem Represents.compare (hs : Represents A g S) (ht : Represents A g T) :
    ∃ a : kˣ, ∀ v, S v = (a : k) • T v := by
  obtain ⟨a,h₁⟩ := hs
  obtain ⟨b,h₂⟩ := ht
  refine ⟨a⁻¹*b,fun v => ?_⟩
  rw [Units.val_mul,mul_smul,← h₂,h₁,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

end Septic.CurveIndex
