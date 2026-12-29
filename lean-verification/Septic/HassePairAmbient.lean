import Septic.AlgebraicTransport
import Septic.HassePairPlace

/-! Записка 55. §6. Алгебраическое замыкание поля пары внутри общего надполя и отражение алгебраичности при вложении. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω] [Algebra K M]
    {a b c u v : Ω} {U F : IntermediateField K Ω}

theorem reflect_pair (j : M →ₐ[K] Ω) {p q z : M}
    (h : IsAlgebraic K⟮j p,j q⟯ (j z)) : IsAlgebraic K⟮p,q⟯ z := by
  let A := K⟮p,q⟯
  letI : Algebra A Ω := (j.toRingHom.comp (algebraMap A M)).toAlgebra
  let f : M →ₐ[A] Ω := { j.toRingHom with commutes' := fun _ => rfl }
  have hm (x : M) (hx : x ∈ A) : IsAlgebraic A (j x) :=
    isAlgebraic_algebraMap (⟨x,hx⟩ : A)
  apply (isAlgebraic_algHom_iff f f.injective).mp
  refine algebraic_adjoin_of (F:=A) ?_ ?_ h
  · intro a
    rw [← j.commutes]
    exact hm _ (A.algebraMap_mem a)
  rintro _ (rfl | hq)
  · exact hm _ (subset_adjoin K _ (by simp))
  obtain rfl := Set.mem_singleton_iff.mp hq
  exact hm _ (subset_adjoin K _ (by simp))

noncomputable abbrev pairClosure (K : Type) [Field K] [Algebra K Ω] (u v : Ω) :=
  (algebraicClosure K⟮u,v⟯ Ω).restrictScalars K

theorem pair_closed [IsAlgClosed Ω] : IsAlgClosed (pairClosure K u v) :=
  (algebraicClosure.isAlgClosure K⟮u,v⟯ Ω).1

theorem pair_algebraic {z : Ω} : z ∈ pairClosure K u v ↔ IsAlgebraic K⟮u,v⟯ z :=
  mem_algebraicClosure_iff

theorem pair_subset : K⟮u,v⟯ ≤ pairClosure K u v :=
  fun _ hx => pair_algebraic.mpr (algebraic_mem_of hx)

theorem coeff_in_pair (h : K⟮b-a,c-a^6⟯ ≤ F) :
    coeffField K a b c ≤ F⟮a⟯.restrictScalars K := by
  have ha := mem_adjoin_simple_self F a
  have hl : F ≤ F⟮a⟯.restrictScalars K := fun z hz => F⟮a⟯.algebraMap_mem (⟨z,hz⟩ : F)
  have hu : b-a ∈ F⟮a⟯ := hl (h (subset_adjoin K {b-a,c-a^6} (Set.mem_insert _ _)))
  have hv : c-a^6 ∈ F⟮a⟯ := hl (h (subset_adjoin K {b-a,c-a^6} (Set.mem_insert_of_mem _ rfl)))
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  change ![a,b,c] i ∈ F⟮a⟯
  fin_cases i
  · exact ha
  · exact (sub_add_cancel b a) ▸ add_mem hu ha
  · exact (sub_add_cancel c (a^6)) ▸ add_mem hv (pow_mem ha 6)

end Septic.HasseWitt
