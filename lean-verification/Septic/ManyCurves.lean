import Septic.ShiftParameters
import Septic.OrbitGenus
import Septic.SeparateClasses

/-! Записка 49, §7. По одной непостоянной точке
для каждого из n сдвигов дают род не меньше n. -/
namespace Septic.ConstantCurve
open IntermediateField Deformation
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {p q : M} {D : IntermediateField k M}

open Density InvariantForm Twist Cubic

theorem many_curves [CharZero k] [CharZero M] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3)
    {n : ℕ} (a : Fin n → pairBase k p q)
    (ha : ∀ i, (a i:M) = shifted p q i)
    (X : Family (fun i => model (a i)) M)
    (hx : ∀ i, Moves (pairBase k p q) (X i))
    {K : IntermediateField (pairBase k p q) M}
    (hk : CurveField (pairBase k p q) K) (he : pointField X ≤ K) :
    n ≤ gapGenus (pairBase k p q) K := by
  let F := pairBase k p q
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure k⟮p,q⟯ M).isAlgClosed
  have hp (i) : a i ≠ 0 ∧ a i ≠ 1728 := by
    have ht : Transcendental k (a i:M) := by
      rw [ha]
      exact (shift_independent hi (show i.val ≠ i.val+1 by omega)).transcendental 0
    constructor
    · intro hz
      rw [hz] at ht
      exact ht isAlgebraic_zero
    · intro hz
      rw [hz] at ht
      exact ht (isAlgebraic_nat _)
  have hc (i j : Fin n) (hij : i ≠ j) : DisjointMaps (model (a i)) (model (a j)) M := by
    have hne := mt Fin.ext hij
    have hs := no_class_map (shift_independent hi hne) hm
    rw [shifted_base k p q hne] at hs
    exact hs _ _ (ha i) (ha j)
  obtain ⟨_,hd,hf⟩ := pair_fiber hi hm
  have hj : Joint X := by
    rintro j c ⟨hu,hs⟩ i
    have hz (l) (hl : l ≠ j) : c l = 0 := hc l j hl _ (hu l)
    by_cases h : i = j
    · subst i
      apply (hu j).ext hd (hx j)
      rwa [Finset.sum_eq_single j (fun l _ hl => by rw [hz _ hl];rfl) (by simp)] at hs
    exact hz _ h
  have hg := hj.generates hd hf (fun i => no_fixed hd hf (hp i).1 (hp i).2)
    (fun i => model_doubles hd hf (hp i).1 (hp i).2)
  simpa using orbit_genus hd (fun i => ⟨a i,(hp i).1,(hp i).2,rfl⟩) hg hk he

end Septic.ConstantCurve
