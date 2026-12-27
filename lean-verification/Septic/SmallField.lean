import Septic.PolynomialCriterion
import Septic.StepDescent
import Septic.Simple

/-! Записки 02 и 39. Одношаговый критерий через алгебраические элементы
над полем аргументов. Доказательство не использует геометрические модели. -/

namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField

variable {E M k : Type} [Field E] [Field M] [Field k]
    [Algebra E M] [Algebra k E] [Algebra k M] [IsScalarTower k E M]

/-- Every element of a Galois-stable subfield D is algebraic over
the inverse image of D in E, even when D does not contain E. -/
theorem algebraic_over_intersection [IsGalois E M] (D : IntermediateField k M)
    (hs : ∀ σ : M ≃ₐ[E] M, ∀ z ∈ D, σ z ∈ D) {z : M} (hz : z ∈ D) :
    IsAlgebraic (D.comap (IsScalarTower.toAlgHom k E M)) z := by
  let F := D.comap (IsScalarTower.toAlgHom k E M)
  let p := minpoly E z
  have hp := minpoly.monic (IsGalois.integral E z)
  have hl : p.map (algebraMap E M) ∈ lifts (algebraMap D M) := by
    refine mem_lift_of_splits_of_roots_mem_range D
      ((splits_id_iff_splits _).mpr (IsGalois.splits E z)) (hp.map _) ?_
    intro a ha
    have e := (mem_roots (hp.map (algebraMap E M)).ne_zero).mp ha
    rw [IsRoot, eval_map_algebraMap] at e
    obtain ⟨σ,rfl⟩ := minpoly.exists_algEquiv_of_root' (IsGalois.integral E z).isAlgebraic e
    exact ⟨⟨σ z, hs σ z hz⟩, rfl⟩
  have he : p ∈ lifts (algebraMap F E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    obtain ⟨b,hb⟩ := (lifts_iff_coeff_lifts _).mp hl n
    rw [coeff_map] at hb
    have hmem : p.coeff n ∈ F := by
      change algebraMap E M (p.coeff n) ∈ D
      rw [← hb]
      exact b.property
    exact ⟨⟨p.coeff n, hmem⟩, rfl⟩
  obtain ⟨q,hq⟩ := he
  change q.map (algebraMap F E) = p at hq
  refine ⟨q, fun e => hp.ne_zero ?_, ?_⟩
  · change p = 0
    rw [← hq, e, Polynomial.map_zero]
  · rw [← aeval_map_algebraMap E, hq]
    exact minpoly.aeval E z

theorem trdeg_intersection_le (E : Type) [Field E] [Algebra k E] [Algebra E M]
    [IsScalarTower k E M] (D : IntermediateField k M) :
    Algebra.trdeg k (D.comap (IsScalarTower.toAlgHom k E M)) ≤ Algebra.trdeg k D := by
  let F := D.comap (IsScalarTower.toAlgHom k E M)
  let ι : F →ₐ[k] D := ((IsScalarTower.toAlgHom k E M).comp F.val).codRestrict
    D.toSubalgebra (fun a => a.property)
  exact trdeg_le_of_injective ι ι.injective

variable [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))

omit [Algebra k E] [IsScalarTower k E M] in
/-- If at least one element of a stable field is outside E, the action
on that field has trivial kernel by simplicity. -/
theorem faithful_of_moved (D : IntermediateField k M)
    (hs : ∀ g : A7, ∀ z ∈ D, ρ g z ∈ D)
    {z : M} (hz : z ∈ D) (hne : z ∉ (⊥ : IntermediateField E M)) :
    ∀ g : A7, (∀ a ∈ D, ρ g a = a) → g = 1 := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  letI := restrictAction ρ.toMonoidHom D hs
  letI := simple_A7
  let φ := MulAction.toPermHom A7 D
  rcases φ.normal_ker.eq_bot_or_eq_top with h | h
  · intro g hg
    rw [← Subgroup.mem_bot, ← h, MonoidHom.mem_ker]
    exact Equiv.Perm.ext (fun a => Subtype.ext (hg a a.property))
  · exfalso
    apply hne
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    obtain ⟨a,rfl⟩ := ρ.surjective σ
    have he : φ a = 1 := MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top a)
    exact congrArg Subtype.val (DFunLike.congr_fun he (⟨z,hz⟩ : D))

/-- One may take the entire relative algebraic closure inside M. -/
theorem compression_iff_small :
    HasCompression k ρ ↔
      ∃ F : IntermediateField k E, Algebra.trdeg k F < 3 ∧
        ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ IsAlgebraic F z := by
  constructor
  · rintro ⟨D,hd,hs,hf⟩
    obtain ⟨g,hg⟩ := exists_ne (1 : A7)
    have h : ¬ ∀ z ∈ D, ρ g z = z := fun h => hg (hf g h)
    push Not at h
    obtain ⟨z,hz,hn⟩ := h
    refine ⟨_, (trdeg_intersection_le E D).trans_lt hd, z, ?_,
      algebraic_over_intersection D ?_ hz⟩
    · intro he
      obtain ⟨b,rfl⟩ := mem_bot.mp he
      exact hn ((ρ g).commutes b)
    · intro σ
      obtain ⟨a,rfl⟩ := ρ.surjective σ
      exact hs a
  · rintro ⟨F,hd,z,hne,hz⟩
    let D := (algebraicClosure F M).restrictScalars k
    have hdeg : Algebra.trdeg k D < 3 := by
      have hh := trdeg_add_eq k F (A := algebraicClosure F M)
      rw [trdeg_eq_zero (R := F), add_zero] at hh
      exact hh ▸ hd
    have hs (g : A7) (a : M) (ha : a ∈ D) : ρ g a ∈ D :=
      (map_mem_algebraicClosure_iff ((ρ g).restrictScalars F).toAlgHom).mpr ha
    exact ⟨D,hdeg,hs,faithful_of_moved ρ D hs (mem_algebraicClosure_iff.mpr hz) hne⟩

end Septic
