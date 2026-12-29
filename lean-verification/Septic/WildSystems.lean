import Septic.FrobeniusKernelAction

/-! Записка 56. §2. Пространство систем точных голоморфных форм. Коммутирующие действия. -/
namespace Septic.Wild
open Finset Module Frobenius KaehlerDifferential
open scoped Classical KaehlerDifferential WithZero
variable {k L : Type} [Field k] [Field L] [Algebra k L] (τ : A7 →* (L ≃ₐ[k] L))

abbrev Forms (k L : Type) [Field k] [Field L] [Algebra k L] :=
  Label → Label → Ω[L⁄k]

noncomputable def systems : Submodule k (Forms k L) where
  carrier := {W | System τ W}
  zero_mem' := by
    refine ⟨fun _ => rfl,fun _ _ => ?_,fun _ => ?_,fun _ _ _ => ?_,fun _ _ =>
      (kernel_mem.mp (kernelSpace k L).zero_mem).1,fun _ _ => (kernel_mem.mp (kernelSpace k L).zero_mem).2⟩
    all_goals simp
  add_mem' := by
    intro W Y hW hY
    change System τ W at hW
    change System τ Y at hY
    have hh (i j : Label) : (W+Y) i j ∈ kernelSpace k L :=
      (kernelSpace k L).add_mem (kernel_mem.mpr ⟨hW.regular i j,hW.exactForm i j⟩)
        (kernel_mem.mpr ⟨hY.regular i j,hY.exactForm i j⟩)
    refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_,fun g i j => ?_,
      fun i j => (kernel_mem.mp (hh i j)).1,fun i j => (kernel_mem.mp (hh i j)).2⟩
    · simp [hW.diag,hY.diag]
    · simp only [Pi.add_apply,hW.skew i j,hY.skew i j,neg_add]
    · simp only [Pi.add_apply,sum_add_distrib,hW.rows,hY.rows,add_zero]
    · simp only [Pi.add_apply,map_add,hW.equiv,hY.equiv]
  smul_mem' := by
    intro c W hW
    change System τ W at hW
    have hh (i j : Label) : (c • W) i j ∈ kernelSpace k L :=
      (kernelSpace k L).smul_mem c (kernel_mem.mpr ⟨hW.regular i j,hW.exactForm i j⟩)
    refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_,fun g i j => ?_,
      fun i j => (kernel_mem.mp (hh i j)).1,fun i j => (kernel_mem.mp (hh i j)).2⟩
    · change c • W i i = 0
      rw [hW.diag,smul_zero]
    · change c • W j i = -(c • W i j)
      rw [hW.skew i j,smul_neg]
    · change ∑ j ∈ univ.erase i, c • W i j = 0
      rw [← smul_sum,hW.rows,smul_zero]
    · change Monodromy.action (τ g) (c • W i j) = c • W (g • i) (g • j)
      rw [LinearEquiv.map_smul,hW.equiv]

noncomputable def translate (σ : L ≃ₐ[k] L) : Forms k L →ₗ[k] Forms k L where
  toFun W i j := Monodromy.action σ (W i j)
  map_add' _ _ := by funext i j;exact map_add _ _ _
  map_smul' c w := by funext i j;exact LinearEquiv.map_smul (Monodromy.action σ) c (w i j)

theorem translate_one (W : Forms k L) : translate 1 W = W := by
  funext i j
  change Monodromy.push (AlgHom.id k L) (W i j) = _
  rw [Monodromy.push_id,LinearMap.id_apply]

theorem translate_mul (σ φ : L ≃ₐ[k] L) (W : Forms k L) :
    translate (σ*φ) W = translate σ (translate φ W) := by
  funext i j
  exact DFunLike.congr_fun (Monodromy.push_comp φ.toAlgHom σ.toAlgHom).symm (W i j)

end Septic.Wild
