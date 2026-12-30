import Septic.TwoParameterPlace

/-! Записка 60. §4. Специализация произвольного независимого набора в заданные константы. -/
namespace Septic.Cost
open MvPolynomial IsLocalRing
variable {F M : Type} [Field F] [Field M] [Algebra F M] {n : ℕ} {x : Fin n → M}

theorem specialize (he : AlgebraicIndependent F x) (c : Fin n → F) :
    ∃ (V : ValuationSubring M) (j : F →+* Resid V),
      (∀ a, Reduces V (algebraMap F M a) (j a)) ∧ ∀ l, Reduces V (x l) (j (c l)) := by
  let I := RingHom.ker (eval c)
  letI : I.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime I
  let i := algebraMap (MvPolynomial (Fin n) F) L
  let g := (aeval x : MvPolynomial (Fin n) F →ₐ[F] M).toRingHom
  have hu (y : I.primeCompl) : IsUnit (g y) := by
    apply isUnit_iff_ne_zero.mpr
    intro hy
    have hz : y.val = 0 := he
      (hy.trans (map_zero g).symm)
    exact Ideal.mem_primeCompl_iff.mp y.property (hz.symm ▸ I.zero_mem)
  let f : L →+* M := IsLocalization.lift hu
  have hf (p : MvPolynomial (Fin n) F) : f (i p) = aeval x p := IsLocalization.lift_eq hu p
  obtain ⟨V,hV,hlocal⟩ := exists_factor_valuationRing f
  let w : L →+* V := f.codRestrict V.toSubring hV
  let j := ((residue V).comp w).comp (i.comp C)
  have hw (p : MvPolynomial (Fin n) F) : V.subtype (w (i p)) = aeval x p := hf p
  have hx (l : Fin n) : residue V (w (i (X l))) = j (c l) := by
    have hu : i (X l - C (c l)) ∈ maximalIdeal L := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L I, RingHom.mem_ker]
      simp
    have hh : residue V (w (i (X l - C (c l)))) = 0 := by
      apply (residue_eq_zero_iff _).mpr
      exact fun h => hu (IsLocalHom.map_nonunit (f := w) _ h)
    rw [map_sub,map_sub,map_sub,sub_eq_zero] at hh
    exact hh
  refine ⟨V,j,fun a => ⟨w (i (C a)),(hw _).trans (aeval_C _ a),rfl⟩,
    fun l => ⟨w (i (X l)),(hw _).trans (aeval_X _ l),hx l⟩⟩

end Septic.Cost
