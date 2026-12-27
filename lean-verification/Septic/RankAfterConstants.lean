import Septic.InvariantTriple

/-! Записка 44, §9. Подсчёт ранга после замены констант.
Из шести возможных независимых координат четыре уходят в базу. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {F k Ω : Type} [Field F] [Field k] [Field Ω] [Algebra F Ω] [Algebra k Ω]
    [Algebra F k] [IsScalarTower F k Ω] {y : Label → Ω}

theorem rank_after_constants (hk : Algebra.trdeg F k = 4) (σ : Ω ≃ₐ[F] Ω)
    (T : IntermediateField F Ω) (ht : Algebra.trdeg F T ≤ 6)
    (hc : ∀ a : k, IsAlgebraic T (σ.symm (algebraMap k Ω a)))
    (hy : ∀ i, normalized y i ∈ T) : crossRank k (σ ∘ y) ≤ 2 := by
  let L := algebraicClosure T Ω
  let D := crossField k (σ ∘ y)
  have he (a : D) : σ.symm (a : Ω) ∈ L := by
    apply mem_algebraicClosure_iff.mpr
    apply transport_adjoin σ.symm.toRingEquiv.toRingHom hc _ (algebraic_mem_of a.property)
    rintro _ ⟨i,rfl⟩
    change IsAlgebraic T (σ.symm (normalized (σ ∘ y) i))
    simp only [normalized,cross,Function.comp_apply,map_div₀,map_sub,map_mul,
      AlgEquiv.symm_apply_apply]
    exact algebraic_mem_of (hy i)
  let j : D →ₐ[F] Ω := σ.symm.toAlgHom.comp (D.val.restrictScalars F)
  let e := j.codRestrict (L.restrictScalars F).toSubalgebra he
  letI : FaithfulSMul T L :=
    (faithfulSMul_iff_algebraMap_injective T L).mpr (algebraMap T L).injective
  letI : FaithfulSMul k D :=
    (faithfulSMul_iff_algebraMap_injective k D).mpr (algebraMap k D).injective
  have hh : Algebra.trdeg F D ≤ Algebra.trdeg F L := trdeg_le_of_injective e e.injective
  rw [← trdeg_add_eq F T (A := L), trdeg_eq_zero (R := T) (A := L),add_zero,
    ← trdeg_add_eq F k (A := D),hk] at hh
  have hl := hh.trans ht
  change Algebra.trdeg k D ≤ (↑(2:ℕ) : Cardinal)
  rw [← Order.lt_succ_iff,Cardinal.succ_natCast]
  by_contra! h
  have hz := (add_le_add (le_refl (4:Cardinal)) h).trans hl
  norm_num at hz

theorem six_parameters (F : Type) [Field F] [Algebra F Ω] (hi : Function.Injective y)
    (t u : Ω) : Algebra.trdeg F (crossField F y)⟮t,u⟯ ≤ 6 := by
  let C := crossField F y
  let T := C⟮t,u⟯
  letI : FaithfulSMul C T :=
    (faithfulSMul_iff_algebraMap_injective C T).mpr (algebraMap C T).injective
  have ht := trdeg_generators C ![t,u]
  have hr : Set.range ![t,u] = {t,u} := by ext a; simp [eq_comm,or_comm]
  rw [hr] at ht
  change Algebra.trdeg F T ≤ 6
  rw [← trdeg_add_eq F C]
  exact (add_le_add (cross_rank_four F hi) ht).trans (by norm_num)

end Septic
