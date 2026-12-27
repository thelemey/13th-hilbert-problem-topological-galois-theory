import Septic.SignedAction
import Mathlib.Tactic.FinCases

/-! Записка 39, §1. Поле коэффициентов и расширение, определяющее
чётность нумерации. Выбор знака квадратного корня не влияет на поле. -/
namespace Septic
open IntermediateField

variable (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev coeffField (a b c : Ω) := adjoin k (Set.range ![a,b,c])

abbrev orientedBase (a b c : Ω) (x : Label → Ω) :=
  adjoin k (insert (delta x) (Set.range ![a,b,c]))

theorem oriented_fg (a b c : Ω) (x : Label → Ω) : (orientedBase k a b c x).FG :=
  fg_adjoin_of_finite ((Set.finite_range _).insert _)

theorem coeff_le_oriented (a b c : Ω) (x : Label → Ω) :
    coeffField k a b c ≤ orientedBase k a b c x :=
  adjoin.mono k _ _ (Set.subset_insert _ _)

theorem delta_mem (a b c : Ω) (x : Label → Ω) : delta x ∈ orientedBase k a b c x :=
  subset_adjoin k _ (Set.mem_insert _ _)

variable {k} {a b c : Ω} {x : Label → Ω}

theorem over_coeff (hx : RootLabels a b c x) {B : IntermediateField k Ω}
    (hle : coeffField k a b c ≤ B) :
    ∃ a' b' c' : B, RootLabels (algebraMap B Ω a') (algebraMap B Ω b')
      (algebraMap B Ω c') x := by
  let y (i : Fin 3) : B := ⟨![a,b,c] i,hle (subset_adjoin k _ (Set.mem_range_self i))⟩
  exact ⟨y 0,y 1,y 2,hx⟩

theorem disc_mem (k : Type) [Field k] [Algebra k Ω] [IsAlgClosed Ω] [CharZero Ω]
    (hx : RootLabels a b c x) : rootDiscriminant x ∈ coeffField k a b c := by
  obtain ⟨_,_,_,hh⟩ := over_coeff hx (le_refl (coeffField k a b c))
  obtain ⟨d,hd⟩ := discriminant_descends hh
  exact hd ▸ d.property

theorem oriented_sqrt (k : Type) [Field k] [Algebra k Ω] (a b c : Ω)
    {d : Ω} (hd : d^2 = rootDiscriminant x) :
    orientedBase k a b c x = adjoin k (insert d (Set.range ![a,b,c])) := by
  rcases eq_or_eq_neg_of_sq_eq_sq d (delta x) (hd.trans (delta_sq x).symm) with rfl|rfl
  · rfl
  · unfold orientedBase
    apply le_antisymm <;> rw [adjoin_le_iff] <;> apply Set.insert_subset
    · simpa using neg_mem (show -delta x ∈ adjoin k (insert (-delta x) (Set.range ![a,b,c]))
        from subset_adjoin k _ (Set.mem_insert _ _))
    · exact (Set.subset_insert _ _).trans (subset_adjoin k _)
    · exact neg_mem (delta_mem k a b c x)
    · exact (Set.subset_insert _ _).trans (subset_adjoin k _)

theorem oriented_trdeg (h : AlgebraicIndependent k ![a,b,c])
    (ht : Algebra.trdeg k Ω = 3) (x : Label → Ω) :
    Algebra.trdeg k (orientedBase k a b c x) = 3 := by
  let B := orientedBase k a b c x
  let y (i : Fin 3) : B := ⟨![a,b,c] i,coeff_le_oriented k a b c x
    (subset_adjoin k _ (Set.mem_range_self i))⟩
  have hi : AlgebraicIndependent k y := AlgebraicIndependent.of_comp B.val h
  exact le_antisymm ((trdeg_le_of_injective B.val B.val.injective).trans ht.le)
    (by simpa using hi.cardinalMk_le_trdeg)

theorem fix_oriented (σ : Ω ≃ₐ[k] Ω) (hs : σ a = a ∧ σ b = b ∧ σ c = c)
    (hd : σ (delta x) = delta x) (z : orientedBase k a b c x) :
    σ (z : Ω) = (z : Ω) := by
  let v := (orientedBase k a b c x).val
  have he : σ.toAlgHom.comp v = v := by
    apply adjoin_algHom_ext k
    rintro u (hu | ⟨i,rfl⟩)
    · exact hu.symm ▸ hd
    · change σ (![a,b,c] i) = ![a,b,c] i
      fin_cases i
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2
  exact DFunLike.congr_fun he z

theorem oriented_realizes [IsAlgClosed Ω] [CharZero Ω]
    (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : Realizes (orientedBase k a b c x) x := by
  intro g
  obtain ⟨σ,hs,hm⟩ := even_motion h hx ht g.property
  have hd := (map_delta_perm σ g.val hm).trans (delta_even x g.property)
  exact ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fix_oriented σ hs hd),hm⟩

end Septic
