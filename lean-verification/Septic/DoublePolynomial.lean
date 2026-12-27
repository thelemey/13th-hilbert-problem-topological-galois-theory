import Septic.DoubleFactor
import Septic.NoTriple
import Mathlib.RingTheory.Valuation.Integral

/-! Записка 46. Многочлен после переноса удвоения с a на единицу.
Его специализация при a = 0, b = 1 и условия целости меток. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

variable {R S : Type} [CommRing R] [CommRing S]

noncomputable def otherDouble (a b : R) : R[X] :=
  (X-C a)*(X-1)^2 * fourFactor a b

theorem fourFactor_monic (a b : R) [Nontrivial R] : (fourFactor a b).Monic := by
  rw [fourFactor,add_assoc,add_assoc,add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem other_monic (a b : R) [Nontrivial R] : (otherDouble a b).Monic := by
  apply Monic.mul _ (fourFactor_monic _ _)
  exact (monic_X_sub_C _).mul ((show (X-(1:R[X])).Monic by
    simpa using monic_X_sub_C (1:R)).pow 2)

theorem other_map (f : R →+* S) (a b : R) :
    (otherDouble a b).map f = otherDouble (f a) (f b) := by
  simp [otherDouble,fourFactor,map_ofNat]

theorem other_special : otherDouble (0:M) 1 = exceptionalSeven M := by
  simp [otherDouble,fourFactor,exceptionalSeven]
  ring

theorem double_points_map {N : Type} [Field N] (f : R →+* N) (u : Label → R) :
    (∏ i, (X-C (u i))).map f = sevenPolynomial (f ∘ u) := by
  simp [sevenPolynomial,pointsPolynomial,Polynomial.map_prod]

theorem reduce_other {V : ValuationSubring M} (ha : Reduces V a 0) (hb : Reduces V b 1)
    (ht : sevenPolynomial t = otherDouble a b) :
    ∃ u : Label → Resid V, (∀ i, Reduces V (t i) (u i)) ∧
      sevenPolynomial u = exceptionalSeven (Resid V) := by
  obtain ⟨A,rfl,hA⟩ := ha
  obtain ⟨B,rfl,hB⟩ := hb
  have hh (i : Label) : IsIntegral V (t i) := by
    refine ⟨otherDouble A B,other_monic _ _,?_⟩
    rw [← eval_map,other_map]
    change eval (t i) (otherDouble (V.subtype A) (V.subtype B)) = 0
    rw [← ht,sevenPolynomial,pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  choose u hu using fun i => IsIntegrallyClosed.algebraMap_eq_of_integral (hh i)
  have he : (∏ i, (X-C (u i))) = otherDouble A B := by
    apply Polynomial.map_injective V.subtype Subtype.val_injective
    rw [double_points_map,other_map,← ht]
    exact congrArg sevenPolynomial (funext hu)
  let φ := IsLocalRing.residue V
  refine ⟨φ ∘ u,fun i => ⟨u i,hu i,rfl⟩,?_⟩
  rw [← double_points_map,he,other_map,show φ A = 0 from hA,show φ B = 1 from hB,other_special]

end Septic
