import Septic.BranchCount
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Критерий полной симметрической группы для неприводимого
многочлена простой степени. Транспозицию можно предъявить
автоморфизмом любого поля, содержащего все корни. -/
namespace Septic.Curve
open Polynomial Equiv

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]
    {p : K[X]} {r : ι → F}

theorem roots_equiv (hn : p ≠ 0) (hd : p.natDegree = Fintype.card ι)
    (hi : Function.Injective r) (hr : ∀ i, aeval (r i) p = 0) :
    p.Splits (algebraMap K F) ∧ ∃ e : ι ≃ p.rootSet F, ∀ i, (e i : F) = r i := by
  classical
  let q := p.map (algebraMap K F)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K F).injective).mpr hn
  have hh : q.natDegree = Fintype.card ι := (natDegree_map _).trans hd
  have he (z : F) : q.eval z = aeval z p := eval_map _ _
  have hx (i : ι) : q.eval (r i) = 0 := (he _).trans (hr i)
  constructor
  · rw [← splits_id_iff_splits,splits_iff_card_roots]
    apply le_antisymm (card_roots' q)
    let S := Finset.univ.image r
    have hc : S.val ⊆ q.roots := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz)
      exact (mem_roots hq).mpr (hx i)
    have hl := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hc)
    rw [← Finset.card_def,show S.card = Fintype.card ι from
      (Finset.card_image_of_injective _ hi).trans Finset.card_univ,← hh] at hl
    exact hl
  · let f : ι → p.rootSet F := fun i => ⟨r i,(mem_rootSet_of_ne hn).mpr (hr i)⟩
    have hf : Function.Bijective f := by
      refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
      intro z
      have hz := (mem_rootSet_of_ne hn).mp z.property
      obtain ⟨i,h⟩ := exhaustive hq hh.le hi hx ((he _).trans hz)
      exact ⟨i,Subtype.ext h⟩
    exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem symmetric_of_swap [CharZero K] [DecidableEq ι] (hp : Irreducible p)
    (hd : p.natDegree = Fintype.card ι) (hc : Nat.Prime (Fintype.card ι))
    (hi : Function.Injective r) (hr : ∀ i, aeval (r i) p = 0)
    (τ : Perm ι) (hs : τ.IsSwap) (σ : F ≃ₐ[K] F) (hσ : ∀ i, σ (r i) = r (τ i)) :
    Nonempty (p.Gal ≃* Perm ι) := by
  classical
  obtain ⟨hl,e,he⟩ := roots_equiv hp.ne_zero hd hi hr
  letI : Fact (p.Splits (algebraMap K F)) := ⟨hl⟩
  let φ := e.symm.permCongrHom.toMonoidHom.comp (Gal.galActionHom p F)
  have hj : Function.Injective φ := e.symm.permCongrHom.injective.comp (Gal.galActionHom_injective p F)
  have ht : τ ∈ φ.range := by
    refine ⟨Gal.restrict p F σ,?_⟩
    ext i
    change e.symm (Gal.galActionHom p F (Gal.restrict p F σ) (e i)) = τ i
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    rw [Gal.galActionHom_restrict,he,he,hσ]
  have hdiv : Fintype.card ι ∣ Nat.card φ.range := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv,← hd]
    exact Gal.prime_degree_dvd_card hp (hd.symm ▸ hc)
  have hs' : φ.range = ⊤ := by
    refine Perm.subgroup_eq_top_of_swap_mem hc ?_ ht hs
    rw [← @Nat.card_eq_fintype_card φ.range]
    exact hdiv
  exact ⟨MulEquiv.ofBijective φ ⟨hj,MonoidHom.range_eq_top.mp hs'⟩⟩

end Septic.Curve
