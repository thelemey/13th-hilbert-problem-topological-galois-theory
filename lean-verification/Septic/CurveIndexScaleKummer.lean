import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Записка 04. §2, лемма 3. Семилистное накрытие, заданное седьмым корнем, с учётом вырожденной степени один. -/
namespace Septic.CurveIndex
open IntermediateField Polynomial Module
open scoped Classical IntermediateField
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L]
    {t : L} {a : E}

theorem scale_kummer (k : Type) [Field k] [Algebra k E] [CharZero k] [IsAlgClosed k]
    (ht : t ^ 7 = algebraMap E L a) (hn : t ≠ 0) (hg : E⟮t⟯ = ⊤) :
    FiniteDimensional E L ∧ IsGalois E L ∧ finrank E L ∣ 7 := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 7
  have he := hz.map_of_injective (algebraMap k E).injective
  have hp : (primitiveRoots 7 E).Nonempty :=
    ⟨_,(mem_primitiveRoots (by decide : 0 < 7)).mpr he⟩
  have hi : IsIntegral E t := (IsAlgebraic.of_pow (by decide : 0 < 7)
    (show IsAlgebraic E (t^7) from ht.symm ▸ isAlgebraic_algebraMap a)).isIntegral
  letI : IsSplittingField E L (X ^ 7 - C a) := by
    constructor
    · rw [← splits_id_iff_splits,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_C,
        Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (he.map_of_injective (algebraMap E L).injective) ht
    rw [eq_top_iff,← IntermediateField.top_toSubalgebra,← hg,
      IntermediateField.adjoin_simple_toSubalgebra_of_integral hi]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff,mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0 < 7) a),
      aeval_def,eval₂_sub,eval₂_X_pow,eval₂_C,ht,sub_self]
  letI : FiniteDimensional E L := IsSplittingField.finiteDimensional L (X ^ 7 - C a)
  by_cases hu : ∀ b : E, b ^ 7 ≠ a
  · have hh := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 7) hu
    exact ⟨inferInstance,isGalois_of_isSplittingField_X_pow_sub_C hp hh L,
      (finrank_of_isSplittingField_X_pow_sub_C hp hh L).dvd⟩
  push_neg at hu
  obtain ⟨b,rfl⟩ := hu
  have hb : algebraMap E L b ≠ 0 := by
    rw [map_pow] at ht
    intro h
    exact pow_ne_zero 7 hn (by rw [ht,h,zero_pow (by decide)])
  have hu' : (t / algebraMap E L b)^7 = 1 := by
    rw [div_pow,ht,map_pow,div_self (pow_ne_zero _ hb)]
  obtain ⟨i,_,hi'⟩ := (he.map_of_injective (algebraMap E L).injective).eq_pow_of_pow_eq_one hu'
  have hm : t ∈ (⊥ : IntermediateField E L) := by
    rw [mem_bot]
    refine ⟨(algebraMap k E z)^i * b,?_⟩
    rw [map_mul,map_pow,hi',div_mul_cancel₀ _ hb]
  have h₁ : finrank E L = 1 := by
    have hh : (⊤ : IntermediateField E L) = ⊥ := hg.symm.trans (adjoin_simple_eq_bot_iff.mpr hm)
    exact (finrank_top E L).symm.trans ((congrArg (fun D : IntermediateField E L =>
      finrank E D) hh).trans IntermediateField.finrank_bot)
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  letI : Normal E L := Normal.of_isSplittingField (X ^ 7 - C (b^7))
  exact ⟨inferInstance,⟨⟩,by rw [h₁];exact one_dvd _⟩

end Septic.CurveIndex
