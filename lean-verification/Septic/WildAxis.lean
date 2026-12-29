import Septic.PairMovement
import Septic.RealizationGroup
import Septic.HassePairAmbient

/-! Записка 56. §5. Транзитивность на корнях над алгебраическим замыканием поля первых двух коэффициентов. -/
namespace Septic.Wild
open Equiv IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)

theorem last_coefficient {z : Ω} (hz : f a b c z = 0) :
    c = -(z^7+a*z^3+b*z^2+1)/z := by
  apply (eq_div_iff (root_ne_zero hz)).mpr
  unfold f at hz
  linear_combination hz

theorem axis_pair (K : Type) [Field K] [Algebra K Ω] (a b : Ω) :
    a ∈ pairBase K a b ∧ b ∈ pairBase K a b :=
  ⟨pair_subset (mem_adjoin_pair_left K a b),pair_subset (mem_adjoin_pair_right K a b)⟩

include hi hx ht

theorem axis_basis (i : Label) : IsTranscendenceBasis (pairBase K a b) ![x i] := by
  let F := pairBase K a b
  obtain ⟨_,hd,hc⟩ := pair_fiber (pair_independent hi) ht
  have hn : Transcendental F (x i) := by
    intro ha
    have hh : x i ∈ algebraicClosure F Ω := mem_algebraicClosure_iff.mpr ha
    rw [show algebraicClosure F Ω = ⊥ from hc] at hh
    obtain ⟨u,hu⟩ := mem_bot.mp hh
    obtain ⟨hp,hq⟩ := axis_pair K a b
    have ht' : c ∈ F := by
      rw [last_coefficient (hx.roots i),← hu]
      have hv : algebraMap F Ω u ∈ F := u.property
      exact F.div_mem (F.neg_mem (F.add_mem (F.add_mem (F.add_mem (pow_mem hv 7)
        (F.mul_mem hp (pow_mem hv 3))) (F.mul_mem hq (pow_mem hv 2))) F.one_mem)) hv
    exact pair_moving hi (isAlgebraic_algebraMap (⟨c,ht'⟩ : F))
  exact (algebraicIndependent_iff_transcendental.mpr hn).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [F,hd])

theorem axis_move [IsAlgClosed Ω] (i j : Label) :
    ∃ g ∈ motions (pairBase K a b) a b c x, g i = j := by
  let F := pairBase K a b
  obtain ⟨σ,hσ⟩ := extend_between_bases (axis_basis hi hx ht i) (axis_basis hi hx ht j)
  have he : σ (x i) = x j := hσ 0
  obtain ⟨hp,hq⟩ := axis_pair K a b
  have ha : σ a = a := σ.commutes (⟨a,hp⟩ : F)
  have hb : σ b = b := σ.commutes (⟨b,hq⟩ : F)
  have hc : σ c = c := by
    conv_lhs => rw [last_coefficient (hx.roots i)]
    rw [last_coefficient (hx.roots j),map_div₀,map_neg,map_add,map_add,map_add,map_pow,
      map_mul,map_mul,map_pow,map_pow,map_one,ha,hb,he]
  obtain ⟨g,hg⟩ := perm_of_roots hx σ ⟨ha,hb,hc⟩
  exact ⟨g,⟨σ,⟨ha,hb,hc⟩,hg⟩,hx.inj ((hg i).symm.trans he)⟩

end Septic.Wild
