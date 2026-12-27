import Septic.ExternalMap
import Septic.MovingRigid

/-! Записка 43, §7. Скорости на кривой после вложения M в Ω.
Их общий столбец определён над M. -/
namespace Septic
open IntermediateField

variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω] {D : IntermediateField k M}
    {t : Label → M}

theorem normalized_image (j : M →ₐ[k] Ω) (t : Label → M) (i : Label) :
    normalized (j ∘ t) i = j (normalized t i) := by
  simp only [normalized,cross,Function.comp_apply,map_div₀,map_mul,map_sub]

theorem normalized_image_outside (r : Realizes k t) (hi : Function.Injective t)
    (j : M →ₐ[k] Ω) : normalized (j ∘ t) 3 ∉ (⊥ : IntermediateField k Ω) := by
  rw [normalized_image]
  intro h
  obtain ⟨z,hz⟩ := mem_bot.mp h
  exact normalized_outside r hi (mem_bot.mpr ⟨z,j.injective ((j.commutes z).trans hz)⟩)

theorem mapped_velocities [CharZero Ω] (hd : Algebra.trdeg k D = 1) (ht : ∀ i, t i ∈ D)
    (j : M →ₐ[k] Ω) :
    ∃ b : Label → M, (∀ i, b i ∈ D) ∧
      ∀ d : Derivation k Ω Ω, ∃ l : Ω, ∀ i, d (j (t i)) = l * j (b i) := by
  have he := (D.equivMap j).trdeg_eq.symm.trans hd
  obtain ⟨c,hc,h⟩ := curve_velocities (D.map j) he (t := j ∘ t) (fun i => ⟨_,ht i,rfl⟩)
  have hc' (i : Label) : ∃ b ∈ D, j b = c i := hc i
  choose b hb hb' using hc'
  refine ⟨b,hb,fun d => ?_⟩
  obtain ⟨l,hl⟩ := h d
  exact ⟨l,fun i => by rw [hb']; exact hl i⟩

theorem mapped_kills_curve [CharZero k] [IsAlgClosed k]
    (hd : Algebra.trdeg k D = 1) (ht : ∀ i, t i ∈ D) (hi : Function.Injective t)
    (r : Realizes k t) (j : M →ₐ[k] Ω) (d : Derivation k Ω Ω)
    (hv : QuadraticVelocity d (j ∘ t)) : ∀ z ∈ D, d (j z) = 0 := by
  have he := (D.equivMap j).trdeg_eq.symm.trans hd
  have hm : normalized t 3 ∈ D := by
    unfold normalized cross
    exact D.div_mem (D.mul_mem (D.sub_mem (ht _) (ht _)) (D.sub_mem (ht _) (ht _)))
      (D.mul_mem (D.sub_mem (ht _) (ht _)) (D.sub_mem (ht _) (ht _)))
  have hn : normalized (j ∘ t) 3 ∈ D.map j := ⟨_,hm,(normalized_image j t 3).symm⟩
  intro z hz
  exact curve_killed (D.map j) he hn (normalized_image_outside r hi j) d
    (normalized_of_velocity d hv 3) _ ⟨z,hz,rfl⟩

end Septic
