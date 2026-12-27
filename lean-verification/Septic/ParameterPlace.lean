import Septic.Reduction
import Septic.MovingAlgebraic

/-! Записка 44, §§4–6. Специализируем трансцендентный параметр в нуль
на всём объемлющем поле. Кольцо нормирования доминирует над локальным
кольцом прямой в начале координат. -/
namespace Septic
open Polynomial IsLocalRing
variable {F M : Type} [Field F] [Field M] [Algebra F M] {e : M}

theorem parameter_place (he : Transcendental F e) :
    ∃ (V : ValuationSubring M) (j : F →+* Resid V),
      (∀ a, Reduces V (algebraMap F M a) (j a)) ∧ Reduces V e 0 := by
  let I := RingHom.ker (evalRingHom (0 : F))
  letI : I.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime I
  let i := algebraMap F[X] L
  let g := (aeval e : F[X] →ₐ[F] M).toRingHom
  have hu (y : I.primeCompl) : IsUnit (g y) := by
    apply isUnit_iff_ne_zero.mpr
    intro hy
    have hz : y.val = 0 := transcendental_iff_injective.mp he
      (hy.trans (map_zero g).symm)
    exact Ideal.mem_primeCompl_iff.mp y.property (hz.symm ▸ I.zero_mem)
  let f : L →+* M := IsLocalization.lift hu
  have hf (p : F[X]) : f (i p) = aeval e p := IsLocalization.lift_eq hu p
  obtain ⟨V,hV,hlocal⟩ := exists_factor_valuationRing f
  let w : L →+* V := f.codRestrict V.toSubring hV
  let j := ((residue V).comp w).comp (i.comp C)
  have hw (p : F[X]) : V.subtype (w (i p)) = aeval e p := hf p
  refine ⟨V,j,fun a => ⟨w (i (C a)),(hw _).trans (aeval_C e a),rfl⟩,
    w (i X),(hw _).trans (aeval_X e),?_⟩
  have hx : i X ∈ maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L I X).mpr
      (RingHom.mem_ker.mpr (eval_X : eval (0 : F) X = 0))
  apply (residue_eq_zero_iff _).mpr
  change ¬ IsUnit (w (i X))
  exact fun h => hx (IsLocalHom.map_nonunit (f := w) _ h)

omit [Algebra F M] in
theorem residue_charZero [CharZero F] (j : F →+* M) : CharZero M where
  cast_injective a b h := by
    apply Nat.cast_injective (R := F)
    apply j.injective
    simpa only [map_natCast] using h

end Septic
