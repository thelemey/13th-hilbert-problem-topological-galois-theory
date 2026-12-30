import Septic.MotionsNormalize
import Septic.CrossRank
import Septic.RankTwo

/-! Записка 61. §7. Поле двойных отношений содержится в поле аффинного класса. Сжатие без присоединения радикала. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}

variable {i j : Label}

theorem cross_le_aff (k : Type) [Field k] [Algebra k M] (hj : y j ≠ y i) :
    crossRank k y ≤ (affRank k y i j : Cardinal) := by
  let z := normed y i j
  have hn := sub_ne_zero.mpr hj
  have he : z = fractional 1 (-(y i)) 0 (y j-y i) ∘ y := by
    funext l
    simp [z,normed,fractional,sub_eq_add_neg]
  have hc : normalized z = normalized y := by
    rw [he]
    exact funext fun l => cross_fractional
      (A:=1) (B:=-(y i)) (C:=0) (D:=y j-y i) (by simpa using hn)
      (fun _ => by simpa using hn) l 0 1 2
  have hl := crossField_le k z
  have ht := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  change Algebra.trdeg k (adjoin k (Set.range (normalized z))) ≤ _ at ht
  rw [hc,← cast_rank k z] at ht
  exact ht

theorem affine_map {Ω : Type} [Field Ω] [Algebra k Ω] (e : M →ₐ[k] Ω)
    (y : Label → M) (i j : Label) : affRank k (e ∘ y) i j = affRank k y i j := by
  have he : normed (e ∘ y) i j = e ∘ normed y i j := by
    funext l
    simp only [normed,Function.comp_apply,map_div₀,map_sub]
  unfold affRank rank
  rw [he,Set.range_comp,← adjoin_map,((adjoin k _).equivMap e).trdeg_eq]

theorem affine_full [IsAlgClosed k] {E : Type} [Field E] [Algebra k E] [Algebra E M]
    [IsScalarTower k E M] [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M))
    (hy : PermutesSeven π y) (hi : Function.Injective y) (hj : y j ≠ y i) :
    0 < affRank k y i j ∧ (affRank k y i j ≤ 2 → HasCompression k π) := by
  have hl := cross_le_aff k hj
  have hp := (crossRank_pos (realizes_constants π hy) hi).trans hl
  constructor
  · exact_mod_cast hp
  intro hh
  have hu : (affRank k y i j : Cardinal) ≤ 2 := by exact_mod_cast hh
  exact ⟨crossField k y,(hl.trans hu).trans_lt (by norm_num),cross_stable π hy hi,
    cross_faithful π hy hi⟩

end Septic.Motions
