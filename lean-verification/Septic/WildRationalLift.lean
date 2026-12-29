import Septic.WildReduction

/-! Записка 56. §5. Подъём коэффициентов рациональной подстановки. Ненулевой знаменатель над трансцендентным параметром. -/
namespace Septic.Wild
open Polynomial IsLocalRing
variable {K M N : Type} [Field K] [Field M] [Field N] {W : ValuationSubring K}
    {V : ValuationSubring M} {j : Resid W →+* Resid V} {i : K →+* M} {a : M} {t : Resid V}

structure Ratio (W : ValuationSubring K) where
  num : (Resid W)[X]
  den : (Resid W)[X]
  nonzero : den ≠ 0

noncomputable def polyLift (p : (Resid W)[X]) : Polynomial W :=
  (Polynomial.map_surjective (IsLocalRing.residue W) residue_surjective p).choose

noncomputable def liftedEval (i : K →+* M) (a : M) (p : (Resid W)[X]) : M :=
  (polyLift p).eval₂ (i.comp W.subtype) a

theorem liftedEval_map (i : K →+* M) (ι : M →+* N) (a : M) (p : (Resid W)[X]) :
    ι (liftedEval i a p) = liftedEval (ι.comp i) (ι a) p := by
  unfold liftedEval
  induction polyLift p using Polynomial.induction_on' with
  | add _ _ h h' => rw [eval₂_add,map_add,h,h',eval₂_add]
  | monomial n r => simp only [eval₂_monomial,map_pow,map_mul,RingHom.comp_apply]

theorem liftedEval_reduces (hi : ∀ r : W, Reduces V (i r.val) (j (IsLocalRing.residue W r)))
    (ha : Reduces V a t) (p : (Resid W)[X]) :
    Reduces V (liftedEval i a p) (p.eval₂ j t) := by
  have he : (polyLift p).map (IsLocalRing.residue W) = p :=
    (Polynomial.map_surjective _ residue_surjective p).choose_spec
  unfold liftedEval
  conv_rhs => rw [← he]
  induction polyLift p using Polynomial.induction_on' with
  | add _ _ h h' =>
    rw [Polynomial.map_add,eval₂_add,eval₂_add]
    exact h.add h'
  | monomial n r =>
    rw [map_monomial,eval₂_monomial,eval₂_monomial]
    exact (hi r).mul (ha.pow _)

namespace Ratio
variable (R : Ratio W)

noncomputable def value (j : Resid W →+* N) (t : N) : N :=
  R.num.eval₂ j t / R.den.eval₂ j t

noncomputable def lift (i : K →+* M) (a : M) : M :=
  liftedEval i a R.num / liftedEval i a R.den

theorem lift_map (i : K →+* M) (ι : M →+* N) (a : M) :
    ι (R.lift i a) = R.lift (ι.comp i) (ι a) := by
  rw [lift,map_div₀,liftedEval_map,liftedEval_map,lift]

theorem lift_reduces (hi : ∀ r : W, Reduces V (i r.val) (j (IsLocalRing.residue W r)))
    (ha : Reduces V a t) (ht : letI := j.toAlgebra; Transcendental (Resid W) t) :
    liftedEval i a R.den ≠ 0 ∧ Reduces V (R.lift i a) (R.value j t) := by
  letI := j.toAlgebra
  have hn : R.den.eval₂ j t ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr R.nonzero
  have hd := liftedEval_reduces hi ha R.den
  exact ⟨hd.ne_zero hn,(liftedEval_reduces hi ha R.num).div hd hn⟩

end Ratio

end Septic.Wild
