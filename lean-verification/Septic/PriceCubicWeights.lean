import Septic.PriceJointIndependent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-! Записка 58. §7. Совместные собственные векторы и оператор суммы по тройке. -/
namespace Septic.Price
open Equiv Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : G →* Module.End k V} {s t : G} {n : ℕ} {u : k} {v : V}

omit [CharZero k] in
theorem common_weight {b : G} (hc : s*b = b*s) (he : (f s).HasEigenvector u v) :
    ∃ (y : k) (w : V), (f s).HasEigenvector u w ∧ (f b).HasEigenvector y w := by
  let W := (f s).eigenspace u
  have hh (x) (hx : x ∈ W) : f b x ∈ W := by
    apply mem_eigenspace_iff.mpr
    rw [← Module.End.mul_apply,← map_mul,hc,map_mul,Module.End.mul_apply,
      mem_eigenspace_iff.mp hx,map_smul]
  obtain ⟨y,w,hw,hy⟩ := eigen_in (f b) W hh ⟨v,he.1,he.2⟩
  exact ⟨y,w,⟨hw,hy.2⟩,hy⟩

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem cubic_annihilator {T : Module.End k V} (ht : T^3 = 1)
    (he : T.HasEigenvector u v) (hu : u ≠ 1) :
    (1+T+T^2 : Module.End k V) v = 0 := by
  have hx := he.pow_apply 3
  rw [ht,Module.End.one_apply] at hx
  have hn : (u^3-1) • v = 0 := by rw [sub_smul,one_smul,← hx,sub_self]
  have h₀ : (1+u+u^2)*(u-1) = 0 := by
    rw [show (1+u+u^2)*(u-1) = u^3-1 by ring]
    exact (smul_eq_zero.mp hn).resolve_right he.2
  have h₁ := (mul_eq_zero.mp h₀).resolve_right (sub_ne_zero.mpr hu)
  rw [LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,he.apply_eq_smul,he.pow_apply]
  simpa only [add_smul,one_smul,zero_smul] using
    (congrArg (fun c : k => c • v) h₁)

omit [CharZero k] [IsAlgClosed k] in
theorem four_annihilator {T : Module.End k V} (ht : T^3 = 1)
    {w : Fin 4 → V} (hi : LinearIndependent k w) (hd : finrank k V ≤ 4)
    (hh : ∀ i, ∃ u : k, u ≠ 1 ∧ T.HasEigenvector u (w i)) :
    1+T+T^2 = 0 := by
  have he := hi.fintype_card_le_finrank
  have hs := hi.span_eq_top_of_card_eq_finrank (he.antisymm (by rwa [Fintype.card_fin]))
  rw [← LinearMap.ker_eq_top,← top_le_iff,← hs,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨u,hn,hu⟩ := hh i
  exact LinearMap.mem_ker.mpr (cubic_annihilator ht hu hn)

end Septic.Price
