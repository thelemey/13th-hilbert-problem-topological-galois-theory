import Septic.CrossTriples

/-! Записка 41, лемма 4. Форма двойных отношений, её критерий
исчезновения и вывод сжатия. -/
namespace Septic
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

noncomputable def theta (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  wedge k (normalized y ∘ crossSlots)

theorem theta_fractional (k : Type) [Field k] [Algebra k M]
    {A B C D : M} (hd : A*D-B*C ≠ 0) (hw : ∀ j, C*y j+D ≠ 0) :
    theta k (fractional A B C D ∘ y) = theta k y := by
  have he : normalized (fractional A B C D ∘ y) = normalized y :=
    funext fun i => cross_fractional hd hw i 0 1 2
  rw [theta,theta,he]

theorem avoid_anchors (hi : Function.Injective y) {v : Triple}
    (hv : AlgebraicIndependent k (normalized y ∘ v)) (i : Fin 3) : 3 ≤ (v i).val := by
  by_contra hn
  have h : ∀ j : Label, ¬ 3 ≤ j.val → j = 0 ∨ j = 1 ∨ j = 2 := by decide
  apply hv.transcendental i
  rw [Function.comp_apply,normalized,cross]
  rcases h _ hn with ha | ha | ha
  · rw [ha,sub_self,zero_mul,zero_div]
    exact isAlgebraic_zero
  · have hh := mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (1 : Label) ≠ 2)))
      (sub_ne_zero.mpr (hi.ne (by decide : (1 : Label) ≠ 0)))
    rw [ha,mul_comm (y 1-y 0),div_self hh]
    exact isAlgebraic_one
  · rw [ha,sub_self,zero_mul,div_zero]
    exact isAlgebraic_zero

theorem normalized_independence (r : Realizes k y) (hi : Function.Injective y) {v : Triple}
    (hv : AlgebraicIndependent k (normalized y ∘ v)) :
    AlgebraicIndependent k (normalized y ∘ crossSlots) := by
  obtain ⟨g,f,h₀,h₁,h₂,hg⟩ := align_omitted v (avoid_anchors hi hv)
  obtain ⟨σ,hσ⟩ := r g
  have he : σ.toAlgHom ∘ (normalized y ∘ v) = (normalized y ∘ crossSlots) ∘ f := by
    funext i
    change σ (normalized y (v i)) = normalized y (crossSlots (f i))
    rw [map_normalized hσ,h₀,h₁,h₂,hg]
    rfl
  have hh := hv.map' (f := σ.toAlgHom) σ.injective
  rw [he] at hh
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
    hh.comp f.symm f.symm.injective

theorem theta_zero_iff [CharZero M] (r : Realizes k y) (hi : Function.Injective y) :
    theta k y = 0 ↔ Algebra.trdeg k (crossField k y) < 3 := by
  have hdeg := trdeg_add_eq k (Algebra.adjoin k (Set.range (normalized y)))
    (A := crossField k y)
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range (normalized y))),add_zero] at hdeg
  rw [theta,wedge_zero_iff_dependent,← hdeg,lt_iff_not_ge]
  apply not_congr
  constructor
  · intro hu
    let R := Algebra.adjoin k (Set.range (normalized y))
    let w : Fin 3 → R := fun i =>
      ⟨normalized y (crossSlots i),Algebra.subset_adjoin (Set.mem_range_self _)⟩
    have hw : AlgebraicIndependent k w := AlgebraicIndependent.of_comp R.val hu
    simpa using hw.cardinalMk_le_trdeg
  · intro ht
    obtain ⟨v,hv⟩ := exists_triple ht
    exact normalized_independence r hi hv

theorem crossField_le (k : Type) [Field k] [Algebra k M] (y : Label → M) :
    crossField k y ≤ adjoin k (Set.range y) := by
  let D := adjoin k (Set.range y)
  have hy (i : Label) : y i ∈ D := subset_adjoin k _ (Set.mem_range_self i)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact D.div_mem (D.mul_mem (D.sub_mem (hy i) (hy 0)) (D.sub_mem (hy 1) (hy 2)))
    (D.mul_mem (D.sub_mem (hy i) (hy 2)) (D.sub_mem (hy 1) (hy 0)))

theorem theta_of_wedge [CharZero M] (r : Realizes k y) (hi : Function.Injective y)
    (u : Triple) (hw : wedge k (y ∘ u) = 0) : theta k y = 0 := by
  have h := (triple_criterion r u).mp ((wedge_zero_iff_dependent k _).mp hw)
  have e := inclusion (crossField_le k y)
  exact (theta_zero_iff r hi).mpr (lt_of_le_of_lt (trdeg_le_of_injective e e.injective) h)

theorem compression_of_theta [CharZero M] {E : Type} [Field E] [Algebra k E] [Algebra E M]
    [IsScalarTower k E M] [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hy : PermutesSeven ρ y) (hi : Function.Injective y) (ht : theta k y = 0) :
    HasCompression k ρ := by
  have r : Realizes k y := fun g => ⟨(ρ g).restrictScalars k,hy g⟩
  exact ⟨crossField k y,(theta_zero_iff r hi).mp ht,
    cross_stable ρ hy hi,cross_faithful ρ hy hi⟩

end Septic
