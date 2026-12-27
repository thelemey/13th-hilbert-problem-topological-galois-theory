import Septic.TwoParameters

/-! Записка 39, §3. Увеличение поля аргументов до степени
трансцендентности ровно два, затем относительное алгебраическое замыкание. -/
namespace Septic
open IntermediateField Cardinal
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E]
    [Algebra E M] {z : M}

theorem trdeg_singleton {x : E} (hx : Transcendental k x) :
    Algebra.trdeg k k⟮x⟯ = 1 := by
  apply le_antisymm
  · have hh := trdeg_generators k (fun _ : Fin 1 => x)
    have hr : Set.range (fun _ : Fin 1 => x) = {x} := by
      ext t
      simp [eq_comm]
    rw [hr] at hh
    simpa using hh
  · rw [Cardinal.one_le_iff_ne_zero]
    intro he
    haveI := trdeg_eq_zero_iff.mp he
    let a : k⟮x⟯ := ⟨x,mem_adjoin_simple_self k x⟩
    exact hx (IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic a))

theorem enlarge_parameter_field (F : IntermediateField k E)
    (ht : Algebra.trdeg k F < Algebra.trdeg k E) (hz : IsAlgebraic F z) :
    ∃ B : IntermediateField k E, F ≤ B ∧ Algebra.trdeg k B = Algebra.trdeg k F + 1 ∧
      IsAlgebraic B z := by
  haveI : Algebra.Transcendental F E := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have he := trdeg_add_eq k F (A := E)
    rw [trdeg_eq_zero (R := F),add_zero] at he
    exact ht.ne he
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := F) (A := E)
  letI : FaithfulSMul F F⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective F F⟮x⟯).mpr (algebraMap F F⟮x⟯).injective
  have he := trdeg_add_eq k F (A := F⟮x⟯)
  rw [trdeg_singleton hx] at he
  exact ⟨F⟮x⟯.restrictScalars k,fun a ha => F⟮x⟯.algebraMap_mem (⟨a,ha⟩ : F),
    he.symm,hz.tower_top F⟮x⟯⟩

theorem dimension_two (F : IntermediateField k E) (ht : Algebra.trdeg k F < 3)
    (he : Algebra.trdeg k E = 3) (hz : IsAlgebraic F z) :
    ∃ B : IntermediateField k E, F ≤ B ∧ Algebra.trdeg k B = 2 ∧ IsAlgebraic B z := by
  have h₂ : Algebra.trdeg k F ≤ 2 := by
    rw [← Order.lt_succ_iff]
    simpa using (show Algebra.trdeg k F < Order.succ (↑(2 : ℕ) : Cardinal) by
      rw [Cardinal.succ_natCast]
      norm_num
      exact ht)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨F,le_rfl,h,hz⟩
  obtain ⟨B,hB,hb,hz'⟩ := enlarge_parameter_field F (ht.trans_eq he.symm) hz
  by_cases hn : Algebra.trdeg k F = 0
  · rw [hn,zero_add] at hb
    obtain ⟨D,hD,hd,hz''⟩ := enlarge_parameter_field B (by rw [hb,he]; norm_num) hz'
    exact ⟨D,hB.trans hD,by rw [hd,hb]; norm_num,hz''⟩
  have h₁ : Algebra.trdeg k F = 1 := by
    apply le_antisymm _ (Cardinal.one_le_iff_ne_zero.mpr hn)
    rw [← Order.lt_succ_iff,show Order.succ (1 : Cardinal) = 2 by
      have h' := Cardinal.succ_natCast.{0} (1 : ℕ)
      norm_num at h'
      exact h']
    exact h
  exact ⟨B,hB,by rw [hb,h₁]; norm_num,hz'⟩

theorem surface_base (F : IntermediateField k E) (ht : Algebra.trdeg k F < 3)
    (he : Algebra.trdeg k E = 3) (hz : IsAlgebraic F z) :
    ∃ C : IntermediateField k E, F ≤ C ∧ Algebra.trdeg k C = 2 ∧
      algebraicClosure C E = ⊥ ∧ IsAlgebraic C z := by
  obtain ⟨B,hB,hb,hz'⟩ := dimension_two F ht he hz
  let D := algebraicClosure B E
  letI : FaithfulSMul B D :=
    (faithfulSMul_iff_algebraMap_injective B D).mpr (algebraMap B D).injective
  have hd := trdeg_add_eq k B (A := D)
  rw [trdeg_eq_zero (R := B),add_zero,hb] at hd
  refine ⟨D.restrictScalars k,hB.trans ?_,hd.symm,algebraicClosure.algebraicClosure_eq_bot B E,
    hz'.tower_top D⟩
  exact fun a ha => D.algebraMap_mem (⟨a,ha⟩ : B)

variable [Algebra k M] [IsScalarTower k E M] [IsGalois E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M))

theorem compression_iff_surface (he : Algebra.trdeg k E = 3) :
    HasCompression k ρ ↔ ∃ C : IntermediateField k E, Algebra.trdeg k C = 2 ∧
      algebraicClosure C E = ⊥ ∧
        ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ IsAlgebraic C z := by
  rw [compression_iff_small]
  constructor
  · rintro ⟨F,ht,z,hne,hz⟩
    obtain ⟨C,_,hc,hcl,hz'⟩ := surface_base F ht he hz
    exact ⟨C,hc,hcl,z,hne,hz'⟩
  · rintro ⟨C,hc,_,hz⟩
    exact ⟨C,by rw [hc]; norm_num,hz⟩

end Septic
