import Septic.RankTwo

/-! Записка 41, лемма 2. На фиксированном этапе проверяем
ранги и сдвиг одним из трёх заданных параметров, а также
равносильный критерий через внешние формы этой же тройки. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero E] [CharZero M] [IsAlgClosed k] [IsGalois E M] [FiniteDimensional E M]
    (ρ : A7 ≃* (M ≃ₐ[E] M)) {x : Label → M} (hρ : PermutesSeven ρ x)
    (hx : Function.Injective x) {b : Fin 3 → E} (hb : IsTranscendenceBasis k b)

include hρ hx hb in
theorem three_shifts (a : Label) (u : Triple) :
    HasCompression k ρ ↔
      ∃ (z : E⟮x a⟯) (y : Label → M) (i : Fin 3),
        (z : M) = y a ∧ y a ∉ (⊥ : IntermediateField E M) ∧
        Algebra.trace E E⟮x a⟯ z = 0 ∧ PermutesSeven ρ y ∧ Function.Injective y ∧
        diffRank k y = 2 ∧ diffRank k (fun j => y j + algebraMap E M (b i)) = 3 ∧
        wedge k (y ∘ u) = 0 ∧
        wedge k ((fun j => y j + algebraMap E M (b i)) ∘ u) ≠ 0 := by
  constructor
  · intro hc
    obtain ⟨y,hy,hi,hs,hr⟩ := rank_two ρ hρ hx hb hc u
    obtain ⟨i,hd⟩ := increase_shift (basis_upstairs (M := M) hb) hs hr
    have hm : y a ∈ E⟮x a⟯ := by
      rw [← IsGalois.fixedField_fixingSubgroup E⟮x a⟯,fixing_simple,mem_fixedField_iff]
      intro σ
      obtain ⟨g,rfl⟩ := ρ.surjective σ
      intro hg
      exact (hy g a).trans (congrArg y (hx ((hρ g a).symm.trans hg)))
    let z : E⟮x a⟯ := ⟨_,hm⟩
    refine ⟨z,y,i,rfl,?_,?_,hy,hi,hr,hd,?_,?_⟩
    · intro he
      obtain ⟨c,hc⟩ := mem_bot.mp he
      obtain ⟨j,hj⟩ := exists_ne a
      obtain ⟨g,hg⟩ := moveLabel a j
      have hh := (ρ g).commutes c
      rw [hc,hy g a,hg] at hh
      exact hj (hi hh)
    · apply (algebraMap E M).injective
      rw [← trace_seven ρ hy E⟮x a⟯ (degree_seven ρ hρ hx a) (a := z) (i := a) rfl,hs,map_zero]
    · by_contra hn
      have hh := (rank_three_iff (realizes_constants ρ hy) u).mpr hn
      omega
    · exact (rank_three_iff
        (realizes_constants ρ (PermutesSeven.translate ρ hy (b i))) u).mp hd.ge
  · rintro ⟨_,y,_,_,_,_,hy,hi,_,_,hz,_⟩
    exact compression_of_orbit ρ u hy hi hz

end Septic
