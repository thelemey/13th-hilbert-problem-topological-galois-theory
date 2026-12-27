import Septic.TwoParameterPlace
import Mathlib.Algebra.Field.ZMod

/-! Записка 47. Смешанная характеристика. На любом поле с семейством
независимых элементов выбираем место с произвольными заданными
вычетами этих элементов в простом поле. -/
namespace Septic
open IsLocalRing MvPolynomial
variable {ι M : Type} [Field M] {x : ι → M} {p : ℕ} [Fact (Nat.Prime p)]

theorem prime_specialization (h : AlgebraicIndependent ℤ x) (y : ι → ZMod p) :
    ∃ (V : ValuationSubring M) (j : ZMod p →+* Resid V),
      ∀ n, Reduces V (x n) (j (y n)) := by
  let e := eval₂Hom (Int.castRingHom (ZMod p)) y
  let I := RingHom.ker e
  letI : I.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime I
  let i := algebraMap (MvPolynomial ι ℤ) L
  let g := (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] M).toRingHom
  have hu (z : I.primeCompl) : IsUnit (g z) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh : z.val = 0 := h (hz.trans (map_zero g).symm)
    exact Ideal.mem_primeCompl_iff.mp z.property (hh.symm ▸ I.zero_mem)
  let f : L →+* M := IsLocalization.lift hu
  obtain ⟨V,hV,hlocal⟩ := exists_factor_valuationRing f
  let w : L →+* V := f.codRestrict V.toSubring hV
  let q := ((residue V).comp w).comp i
  have hk : I ≤ RingHom.ker q := by
    intro a ha
    have hh : i a ∈ maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L I a).mpr ha
    apply (residue_eq_zero_iff _).mpr
    exact fun h => hh (IsLocalHom.map_nonunit (f := w) _ h)
  have he : Function.Surjective e := by
    intro a
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective a
    exact ⟨m,map_intCast e m⟩
  let j := RingHom.liftOfSurjective e he (⟨q,hk⟩ : {r // RingHom.ker e ≤ RingHom.ker r})
  have hj (a : MvPolynomial ι ℤ) : j (e a) = q a := by
    simp [j,RingHom.liftOfRightInverse_comp_apply]
  refine ⟨V,j,fun n => ⟨w (i (X n)),?_,?_⟩⟩
  · exact (IsLocalization.lift_eq hu (X n)).trans (aeval_X x n)
  · have hh : e (X n) = y n := eval₂Hom_X' _ _ _
    exact (hj (X n)).symm.trans (congrArg j hh)

end Septic
