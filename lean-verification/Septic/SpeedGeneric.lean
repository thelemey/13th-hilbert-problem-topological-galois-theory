import Septic.SpeedBlock

/-! Записка 48. Вместо раскрытия определителя общего вида
достаточно проверить одну пару p=0, q=1 над полем кривой.
Любая независимая пара даёт ненулевое значение. -/
namespace Septic
variable {R S : Type} [CommRing R] [CommRing S] {M : Type} [Field M]
    {t b : Label → M} {p q : M}
open MvPolynomial

noncomputable def speedTest (M : Type) [Field M] : MvPolynomial (Label ⊕ Label) M :=
  (speedBlock (X ∘ Sum.inl) (X ∘ Sum.inr) 0 1).det

theorem speedTest_eval (t b : Label → M) :
    eval (Sum.elim t b) (speedTest M) = (speedBlock t b 0 1).det := by
  rw [speedTest,speed_det_map,map_zero,map_one]
  congr 2 <;> funext i <;> simp

theorem speedTest_ne (M : Type) [Field M] [CharZero M] : speedTest M ≠ 0 := by
  intro h
  apply SpeedSample.block_nonzero M
  rw [SpeedSample.block,← speedTest_eval,h,map_zero]

variable {F : Type} [Field F] [Algebra F M]

def speedDet (t b : Label → R) (p q : R) := (speedBlock t b p q).det

theorem speedDet_map (φ : R →+* S) (t b : Label → R) (p q : R) :
    φ (speedDet t b p q) = speedDet (φ ∘ t) (φ ∘ b) (φ p) (φ q) :=
  speed_det_map φ t b p q

theorem speed_independent (u v : Label → F) (hi : AlgebraicIndependent F ![q,p])
    (hd : (speedBlock u v 0 1).det ≠ 0) :
    (speedBlock (algebraMap F M ∘ u) (algebraMap F M ∘ v) p q).det ≠ 0 := by
  let P : MvPolynomial (Fin 2) F := (speedBlock (C ∘ u) (C ∘ v) (X 1) (X 0)).det
  have he : aeval ![q,p] P =
      (speedBlock (algebraMap F M ∘ u) (algebraMap F M ∘ v) p q).det := by
    let φ := (aeval ![q,p] : MvPolynomial (Fin 2) F →ₐ[F] M).toRingHom
    change φ (speedBlock _ _ _ _).det = _
    rw [speed_det_map]
    simp [φ,Function.comp_def]
  have hf : eval ![1,0] P = (speedBlock u v 0 1).det := by
    unfold P
    rw [speed_det_map]
    simp [Function.comp_def]
  intro hz
  have hh := hi.eq_zero_of_aeval_eq_zero P (he.trans hz)
  exact hd (hf.symm.trans (by rw [hh,map_zero]))


theorem speed_independent_of_lift (u v : Label → F) (hi : AlgebraicIndependent F ![q,p])
    (hu : algebraMap F M ∘ u = t) (hv : algebraMap F M ∘ v = b)
    (hd : (speedBlock t b 0 1).det ≠ 0) : (speedBlock t b p q).det ≠ 0 := by
  subst t b
  apply speed_independent u v hi
  intro he
  change speedDet u v 0 1 = 0 at he
  change speedDet (algebraMap F M ∘ u) (algebraMap F M ∘ v) 0 1 ≠ 0 at hd
  have hh := speedDet_map (algebraMap F M) u v 0 1
  rw [he,map_zero,map_one] at hh
  exact hd hh.symm

end Septic
