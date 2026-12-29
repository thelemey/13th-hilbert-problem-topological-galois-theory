import Septic.TorusCoefficients
import Mathlib.FieldTheory.Galois.Basic

/-! Записка 57. §2. Восстановление радикалов из знаковых сумм и поле разложения Pₙ. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
open Polynomial

def bit (i : Fin n) : Bits n := fun j => if j = i then 1 else 0

theorem wave_sub (y : Fin n → Ω) (i : Fin n) :
    wave y 0 - wave y (bit i) = 2*y i := by
  rw [wave,wave,← sum_sub_distrib,sum_eq_single i]
  · simp [bit,twist,signed,two_mul]
  · intro j _ hj
    simp [bit,twist,signed,hj]
  simp

theorem wave_generate [CharZero Ω] (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) :
    adjoin k (Set.range (wave y)) = generated k y := by
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro _ ⟨e,rfl⟩
    exact (generated k y).sum_mem fun i _ =>
      (signed_mem _).mpr (subset_adjoin k _ (Set.mem_range_self i))
  rintro _ ⟨i,rfl⟩
  let F := adjoin k (Set.range (wave y))
  have he (e) : wave y e ∈ F := subset_adjoin k _ (Set.mem_range_self e)
  have hh := F.div_mem (F.sub_mem (he 0) (he (bit i))) (show (2:Ω) ∈ F from ofNat_mem F 2)
  rwa [wave_sub,mul_div_cancel_left₀ _ (show (2:Ω) ≠ 0 by norm_num)] at hh

theorem splitting [CharZero Ω] {p : Polynomial k}
    (hp : p.map (algebraMap k Ω) = poly y) (ht : generated k y = ⊤) :
    IsSplittingField k Ω p := by
  have hn : p ≠ 0 := by
    intro he
    exact (poly_monic y).ne_zero (by rw [← hp,he,Polynomial.map_zero])
  have hr : p.rootSet Ω = Set.range (wave y) := by
    ext z
    rw [mem_rootSet_of_ne hn,← eval_map_algebraMap,hp,poly_roots]
    rfl
  rw [isSplittingField_iff_intermediateField,hr,wave_generate,ht]
  refine ⟨?_,rfl⟩
  apply (splits_id_iff_splits _).mp
  rw [hp,poly,pointsPolynomial]
  exact splits_prod _ fun i _ => splits_X_sub_C _

variable [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
include hi hy

theorem splits_over :
    let F := generated k x
    let L := radicals k x y
    ∃ p : Polynomial F, p.map (algebraMap F Ω) = poly y ∧
      p.map (algebraMap F L) = poly (inside F y) ∧ IsSplittingField F L p := by
  intro F L
  have hp : poly y ∈ lifts (algebraMap F Ω) := (lifts_iff_coeff_lifts _).mpr
    (fun d => ⟨⟨_,algebra_adjoin_le_adjoin k _ (coefficients hi hy d)⟩,rfl⟩)
  obtain ⟨p,he⟩ := (lifts_iff_set_range _).mp hp
  have hh : p.map (algebraMap F L) = poly (inside F y) := by
    apply Polynomial.map_injective L.val.toRingHom L.val.injective
    rw [Polynomial.map_map,poly_map]
    exact he
  exact ⟨p,he,hh,splitting hh (inside_top F y)⟩

theorem radical_galois :
    FiniteDimensional (generated k x) (radicals k x y) ∧
    IsGalois (generated k x) (radicals k x y) := by
  obtain ⟨p,_,_,hp⟩ := splits_over hi hy
  letI := IsSplittingField.finiteDimensional (radicals k x y) p
  letI : Normal (generated k x) (radicals k x y) := Normal.of_isSplittingField p
  exact ⟨inferInstance,⟨⟩⟩

end Septic.Torus
