import Septic.CurveIndexLiftProducts

/-! Записка 04. §2, лемма 3. Нормировка представителя элемента конечного порядка. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {x y : G} {d : ℕ}

omit [Group G] in
theorem Represents.adjust (h : Represents A g S) (a : kˣ) :
    Represents A g (S.trans (LinearEquiv.smulOfUnit a)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b*a⁻¹,fun v => ?_⟩
  change _ = _ • (a : k) • S v
  rw [smul_smul,← Units.val_mul,inv_mul_cancel_right,hb]

omit [Group G] in
theorem Represents.swap (hs : Represents A g S) (ht : Represents A h T)
    (he : Commute (A g) (A h)) : Commute S T := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  apply LinearEquiv.ext
  intro v
  have hh := DFunLike.congr_fun he.eq v
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,hb,map_smul,ha,ha,map_smul,hb,
    smul_smul,smul_smul,mul_comm (b : k)] at hh
  exact smul_right_injective V (mul_ne_zero a.ne_zero b.ne_zero) hh

theorem HasMultiplier.normalize [IsAlgClosed k] (ha : HasMultiplier A c)
    (hm : 0 < m) (hx : x^m = 1) : ∃ S, Represents A x S ∧ S^m = 1 := by
  have hh := ha.rep_pow (represents_self A x) m
  rw [hx] at hh
  obtain ⟨a,he⟩ := ha.rep_one.compare hh
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
  have hn : z ≠ 0 := by
    intro h
    exact a.ne_zero (by rw [← hz,h,zero_pow hm.ne'])
  let R := (A x).trans (LinearEquiv.smulOfUnit (Units.mk0 z hn))
  refine ⟨R,(represents_self A x).adjust _,?_⟩
  have hu (i : ℕ) (v : V) : (R^i) v = z^i • (A x ^ i) v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' R,LinearEquiv.mul_apply,ih]
      change z • A x (z^i • (A x ^ i) v) = _
      rw [map_smul,smul_smul,pow_succ' z,pow_succ' (A x),LinearEquiv.mul_apply]
  apply LinearEquiv.ext
  intro v
  rw [hu,hz]
  exact (he v).symm

end Septic.CurveIndex
