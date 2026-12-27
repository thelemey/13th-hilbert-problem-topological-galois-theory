import Septic.Reduction
import Septic.MovingAlgebraic

/-! Записка 46. Одновременно специализируем два независимых
параметра в нуль и единицу на всём объемлющем поле. -/
namespace Septic
open MvPolynomial IsLocalRing
variable {F M : Type} [Field F] [Field M] [Algebra F M] {a b : M}

theorem two_parameter_place (he : AlgebraicIndependent F ![a,b]) :
    ∃ (V : ValuationSubring M) (j : F →+* Resid V),
      (∀ a, Reduces V (algebraMap F M a) (j a)) ∧ Reduces V a 0 ∧ Reduces V b 1 := by
  let I := RingHom.ker (eval ![(0 : F),1])
  letI : I.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime I
  let i := algebraMap (MvPolynomial (Fin 2) F) L
  let g := (aeval ![a,b] : MvPolynomial (Fin 2) F →ₐ[F] M).toRingHom
  have hu (y : I.primeCompl) : IsUnit (g y) := by
    apply isUnit_iff_ne_zero.mpr
    intro hy
    have hz : y.val = 0 := he
      (hy.trans (map_zero g).symm)
    exact Ideal.mem_primeCompl_iff.mp y.property (hz.symm ▸ I.zero_mem)
  let f : L →+* M := IsLocalization.lift hu
  have hf (p : MvPolynomial (Fin 2) F) : f (i p) = aeval ![a,b] p := IsLocalization.lift_eq hu p
  obtain ⟨V,hV,hlocal⟩ := exists_factor_valuationRing f
  let w : L →+* V := f.codRestrict V.toSubring hV
  let j := ((residue V).comp w).comp (i.comp C)
  have hw (p : MvPolynomial (Fin 2) F) : V.subtype (w (i p)) = aeval ![a,b] p := hf p
  have hx (n : Fin 2) : residue V (w (i (X n))) = j (![(0:F),1] n) := by
    have hu : i (X n - C (![(0:F),1] n)) ∈ maximalIdeal L := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L I, RingHom.mem_ker]
      simp
    have hh : residue V (w (i (X n - C (![(0:F),1] n)))) = 0 := by
      apply (residue_eq_zero_iff _).mpr
      exact fun h => hu (IsLocalHom.map_nonunit (f := w) _ h)
    rw [map_sub,map_sub,map_sub,sub_eq_zero] at hh
    exact hh
  refine ⟨V,j,fun a => ⟨w (i (C a)),(hw _).trans (aeval_C _ a),rfl⟩,
    ⟨w (i (X 0)),(hw _).trans (aeval_X _ 0),?_⟩,w (i (X 1)),(hw _).trans (aeval_X _ 1),?_⟩
  · exact (hx 0).trans (map_zero j)
  · exact (hx 1).trans (map_one j)

end Septic
