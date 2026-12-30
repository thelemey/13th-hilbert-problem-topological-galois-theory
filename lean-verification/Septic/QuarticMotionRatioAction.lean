import Septic.LabelField
import Septic.Simple
import Septic.MotionsNormalize

/-! Записка 62. §9. Действие на нормированных разностях не зависит от выбора продолжений. -/
namespace Septic.QuarticMotion
open IntermediateField Motions Equiv
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

noncomputable abbrev affineField (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  adjoin k (Set.range (normed y 0 1))

theorem all_ratios_mem (k : Type) [Field k] [Algebra k M] (hy : Function.Injective y)
    (i j l : Label) : normed y i j l ∈ affineField k y := by
  have hn := sub_ne_zero.mpr (hy.ne (by decide : (1 : Label) ≠ 0))
  have hm (a : Label) : normed y 0 1 a ∈ affineField k y :=
    subset_adjoin k _ (Set.mem_range_self _)
  have he := div_mem (sub_mem (hm l) (hm i)) (sub_mem (hm j) (hm i))
  rwa [normed,normed,normed,← sub_div,← sub_div,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right,div_div_div_cancel_right₀ hn] at he

theorem affine_action (h : Realizes k y) (hy : Function.Injective y) :
    ∃ ρ : A7 →* (affineField k y ≃ₐ[k] affineField k y), ∀ (g : A7) (i : Label),
      (ρ g (labelIn k (normed y 0 1) i) : M) = normed y (g • 0) (g • 1) (g • i) := by
  choose σ hσ using h
  let D := affineField k y
  have hs (g : A7) : D ≤ D.comap (σ g).toAlgHom := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change σ g (normed y 0 1 i) ∈ D
    rw [normed,map_div₀,map_sub,map_sub,hσ,hσ,hσ]
    exact all_ratios_mem k hy _ _ _
  let f (g : A7) : D →ₐ[k] D :=
    ((σ g).toAlgHom.comp D.val).codRestrict D.toSubalgebra (fun z => hs g z.property)
  have ho : f 1 = AlgHom.id k D := by
    apply adjoin_algHom_ext k
    rintro _ ⟨i,rfl⟩
    apply Subtype.ext
    change σ 1 (normed y 0 1 i) = normed y 0 1 i
    simp only [normed,map_div₀,map_sub,hσ,one_smul]
  have hm (g l : A7) : f (g*l) = (f g).comp (f l) := by
    apply adjoin_algHom_ext k
    rintro _ ⟨i,rfl⟩
    apply Subtype.ext
    change σ (g*l) (normed y 0 1 i) = σ g (σ l (normed y 0 1 i))
    simp only [normed,map_div₀,map_sub,hσ,mul_smul]
  let e (g : A7) : D ≃ₐ[k] D := AlgEquiv.ofAlgHom (f g) (f g⁻¹)
    (by rw [← hm,mul_inv_cancel,ho]) (by rw [← hm,inv_mul_cancel,ho])
  let ρ : A7 →* (D ≃ₐ[k] D) :=
    { toFun := e
      map_one' := AlgEquiv.ext fun a => DFunLike.congr_fun ho a
      map_mul' := fun g l => AlgEquiv.ext fun a => DFunLike.congr_fun (hm g l) a }
  refine ⟨ρ,fun g i => ?_⟩
  change σ g (normed y 0 1 i) = _
  simp only [normed,map_div₀,map_sub,hσ]

end Septic.QuarticMotion
