import Septic.HasseSpecializationTest

/-! Записка 55. Теорема 1 для u = b − a, v = c − a⁶. Произвольное алгебраическое расширение в фиксированном замыкании. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [CharZero Ω] {a b c : Ω} {r : k} {x : Label → Ω}
    (hr : r^2 = 21) (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)

include hr hi hx

set_option maxHeartbeats 650000 in
theorem pair_conclusion {D : IntermediateField k Ω} (hd : D ≤ pairClosure k (b-a) (c-a^6)) :
    Conclusion a b c x (orientedBase k a b c x ⊔ D) (algebraMap k Ω ((3+2*r)/9)) := by
  let F := pairClosure k (b-a) (c-a^6)
  letI : IsAlgClosed F := pair_closed
  let U := F⟮a⟯.restrictScalars k
  have hc : coeffField k a b c ≤ U := coeff_in_pair pair_subset
  have hD : D ≤ U := hd.trans (show F ≤ U from fun z hz =>
    F⟮a⟯.algebraMap_mem (⟨z,hz⟩ : F))
  have hm (i : Fin 3) : ![a,b,c] i ∈ U := hc (subset_adjoin k _ (Set.mem_range_self i))
  let B : F⟮a⟯ := ⟨b,hm 1⟩
  let C : F⟮a⟯ := ⟨c,hm 2⟩
  have hh := split_specializes hr hi (F:=F) le_rfl B C rfl rfl x
  exact Specializes.conclusion (U:=U) (A:=parameter F a) (B:=B) (C:=C)
    (l:=(3+2*r)/9) hh hx hD

theorem pair_theorem (D : IntermediateField k⟮b-a,c-a^6⟯ Ω)
    [Algebra.IsAlgebraic k⟮b-a,c-a^6⟯ D] :
    let K := orientedBase k a b c x
    let L := septicField k a b c x
    let E := K ⊔ D.restrictScalars k
    E ⊓ L.restrictScalars k = K ∧
      ∀ (i : Label) (w : Ω), w ∈ E⟮x i⟯ →
        Ninety.f (algebraMap k Ω ((3+2*r)/9)) w ∈ E → w ∈ E :=
  pair_conclusion hr hi hx (D:=D.restrictScalars k) (le_algebraicClosure _ _ D)

end Septic.HasseWitt
