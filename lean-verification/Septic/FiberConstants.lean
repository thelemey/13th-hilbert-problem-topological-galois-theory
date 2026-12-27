import Septic.BalancedExclusion

/-! Записка 45, §§6–8. Координаты в поле констант слоя
и вложение этого поля в поле вычетов. -/
namespace Septic
open IntermediateField IsLocalRing
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t y : Label → M}
    {p q s : M} {D : IntermediateField k M} {V : ValuationSubring M}

theorem BranchFiber.projective (h : BranchFiber y t p q s) :
    ProjectivePair t (fun i => y i^2) := by
  refine ⟨s,-s*p,1,-q,?_,fun i => ?_⟩
  · convert mul_ne_zero h.scale (sub_ne_zero.mpr h.distinct) using 1
    ring
  · dsimp only
    rw [one_mul,← sub_eq_add_neg,h.square,moving,mul_left_comm,mul_div_cancel₀ _ (h.right i)]
    ring

theorem BranchFiber.free [IsAlgClosed k] (h : BranchFiber y t p q s)
    (r : Realizes k y) (hi : Function.Injective y) : FreeCross k t := by
  have hr : Realizes k (fun i => y i^2) := by
    intro g
    obtain ⟨σ,hσ⟩ := r g
    exact ⟨σ,fun i => by rw [map_pow,hσ]⟩
  exact (free_cross hr (square_injective r hi)).projective h.projective.symm

theorem residue_embedding (hd : ∀ a ∈ D, a ∈ V) :
    ∃ φ : D →+* Resid V, ∀ a : D, Reduces V (a : M) (φ a) := by
  let j : D →+* V := D.val.toRingHom.codRestrict V.toSubring (fun a => hd a a.property)
  exact ⟨(residue V).comp j,fun a => ⟨j a,rfl,rfl⟩⟩

theorem free_reduction (hd : ∀ a ∈ D, a ∈ V) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) (hf : FreeCross k t)
    {u : Label → Resid V} (hu : ∀ i, Reduces V (t i) (u i)) :
    Function.Injective u ∧ ∃ _ : Algebra k (Resid V), FreeCross k u := by
  obtain ⟨φ,hφ⟩ := residue_embedding hd
  letI : Algebra k (Resid V) := (φ.comp (algebraMap k D)).toAlgebra
  let j : D →ₐ[k] Resid V := { φ with commutes' := fun _ => rfl }
  refine ⟨?_,inferInstance,hf.residue ht j hφ hu⟩
  intro i l he
  have ha := (hu i).unique (hφ ⟨t i,ht i⟩)
  have hb := (hu l).unique (hφ ⟨t l,ht l⟩)
  exact hi (congrArg Subtype.val (φ.injective (ha.symm.trans (he.trans hb))))

end Septic
