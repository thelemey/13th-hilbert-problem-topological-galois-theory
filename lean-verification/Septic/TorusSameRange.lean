import Septic.TorusSamples

/-! Записка 57. §3. Восстановление изоморфизма алгебр по вложению образов и оценке размерности. -/
namespace Septic.Torus
open Module

variable {C A T V : Type} [Field C] [CommRing A] [CommRing T] [CommRing V]
  [Algebra C A] [Algebra C T] [Algebra C V] [FiniteDimensional C T] [FiniteDimensional C A]

theorem same_range (f : A →ₐ[C] V) (g : T →ₐ[C] V) (hi : Function.Injective f)
    (hl : f.range ≤ g.range) (hd : finrank C T ≤ finrank C A) :
    ∃ e : T ≃ₐ[C] A, ∀ t, f (e t) = g t := by
  let e := AlgEquiv.ofInjective f hi
  have hf : finrank C f.range = finrank C A := e.toLinearEquiv.finrank_eq.symm
  have hg : finrank C g.range ≤ finrank C T := g.toLinearMap.finrank_range_le
  letI : FiniteDimensional C g.range :=
    Module.Finite.of_surjective g.rangeRestrict.toLinearMap g.rangeRestrict_surjective
  have he : f.range = g.range := Subalgebra.eq_of_le_of_finrank_le hl (hg.trans (hd.trans hf.ge))
  let p := e.symm.toAlgHom.comp (g.codRestrict f.range (fun t => he.symm ▸ g.mem_range_self t))
  have hp (t) : f (p t) = g t :=
    congrArg Subtype.val (e.apply_symm_apply (⟨g t,he.symm ▸ g.mem_range_self t⟩ : f.range))
  have hs : Function.Surjective p := by
    intro a
    obtain ⟨t,ht⟩ := hl (f.mem_range_self a)
    exact ⟨t,hi ((hp _).trans ht)⟩
  have hd' : finrank C T = finrank C A :=
    hd.antisymm (by rw [← hf,he];exact hg)
  have hu := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=p.toLinearMap) hd').mpr hs
  exact ⟨AlgEquiv.ofBijective p ⟨hu,hs⟩,hp⟩

end Septic.Torus
