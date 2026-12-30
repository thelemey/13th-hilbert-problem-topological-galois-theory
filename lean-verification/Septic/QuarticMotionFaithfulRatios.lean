import Septic.QuarticMotionRatioAction

/-! Записка 62. §9. Точность действия A₇ на поле нормированных разностей. -/
namespace Septic.QuarticMotion
open IntermediateField Motions Equiv
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

theorem faithful_ratios (h : Realizes k y) (hy : Function.Injective y) :
    ∃ ρ : A7 →* (affineField k y ≃ₐ[k] affineField k y), Function.Injective ρ ∧
      ∀ (g : A7) (i : Label), (ρ g (labelIn k (normed y 0 1) i) : M) =
        normed y (g • 0) (g • 1) (g • i) := by
  obtain ⟨ρ,hρ⟩ := affine_action h hy
  refine ⟨ρ,?_,hρ⟩
  letI := simple_A7
  apply (MonoidHom.ker_eq_bot_iff ρ).mp
  apply ρ.normal_ker.eq_bot_or_eq_top.resolve_right
  intro hc
  let g : A7 := ⟨swap 2 3 * swap 2 4, (Perm.isThreeCycle_swap_mul_swap_same
    (by decide : (2 : Label) ≠ 3) (by decide : (2 : Label) ≠ 4)
    (by decide : (3 : Label) ≠ 4)).mem_alternatingGroup⟩
  have he := hρ g 2
  have hg : ρ g = 1 := MonoidHom.mem_ker.mp (hc.symm ▸ (Subgroup.mem_top g))
  rw [hg,show g • (0 : Label) = 0 by decide,show g • (1 : Label) = 1 by decide,
    show g • (2 : Label) = 4 by decide] at he
  change (y 2 - y 0) / (y 1 - y 0) = (y 4 - y 0) / (y 1 - y 0) at he
  have hn := sub_ne_zero.mpr (hy.ne (by decide : (1 : Label) ≠ 0))
  exact hy.ne (by decide : (2 : Label) ≠ 4) (sub_left_inj.mp ((div_left_inj' hn).mp he))

end Septic.QuarticMotion
