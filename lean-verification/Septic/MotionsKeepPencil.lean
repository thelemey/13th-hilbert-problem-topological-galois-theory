import Septic.MotionsKeepCoordinates
import Septic.MotionsKeepBasis

/-! Записка 61. §6. Специализация на общем члене пучка сохраняет указанные независимые переменные. -/
namespace Septic.Motions
open IntermediateField Cardinal
open scoped Classical IntermediateField
variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B] [Algebra B Ω]
    [Algebra F Ω] [IsScalarTower F B Ω] {a : Ω} {f g : B} {ι : Type} {y : ι → B}

variable {k R : Type} [Field k] [Field R] [Algebra F k] [Algebra F R]
    [Algebra k R] [IsScalarTower F k R] {u : Fin 2 → k}

theorem keep_pencil [CharZero B] (ha : Transcendental B a)
    (hi : AlgebraicIndependent F (Sum.elim ![f] y))
    (hu : IsTranscendenceBasis F u)
    (j : B⟮a⟯ →ₐ[F] R)
    (hz : j (AdjoinSimple.gen B a) = algebraMap k R (u 1))
    (hb : j (intercept (AdjoinSimple.gen B a) f g) = algebraMap k R (u 0)) :
    AlgebraicIndependent k (j ∘ algebraMap B B⟮a⟯ ∘ y) := by
  obtain ⟨hy,hf⟩ := AlgebraicIndependent.sumElim_iff.mp hi
  have ht := algebraicIndependent_iff_transcendental.mp (algebraicIndependent_adjoin_iff.mpr hf)
  have he := (keep_coordinates ha hy ht g).map' j.injective
  apply independent_over_basis hu
  let z := AdjoinSimple.gen B a
  have hh : Sum.elim (algebraMap k R ∘ u) (j ∘ algebraMap B B⟮a⟯ ∘ y) =
      j ∘ Sum.elim ![intercept z f g,z] (algebraMap B B⟮a⟯ ∘ y) := by
    funext l
    cases l with
    | inr i => rfl
    | inl i =>
      fin_cases i
      · exact hb.symm
      · exact hz.symm
  rw [hh]
  exact he

end Septic.Motions
