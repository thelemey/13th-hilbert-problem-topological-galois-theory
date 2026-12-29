import Septic.HasseResidueClosed
import Septic.HamiltonPoints
import Mathlib.FieldTheory.Separable

/-! Записка 55. §7. Целость семи корней и редукция разложения монического многочлена. -/
namespace Septic.HasseWitt
open Finset Polynomial IsLocalRing
variable {M : Type} [Field M] {V : ValuationSubring M} {x : Label → M} {a b c : M}
    {p q r : Resid V}

noncomputable def integral_septic {R : Type} [CommRing R] (a b c : R) : R[X] :=
  X^7 + C a * X^3 + C b * X^2 + C c * X + 1

theorem integral_septic_monic {R : Type} [CommRing R] [Nontrivial R] (a b c : R) :
    (integral_septic a b c).Monic := by
  simp only [integral_septic,add_assoc]
  apply monic_X_pow_add
  compute_degree!

theorem integral_septic_map {R : Type} [CommRing R] (g : R →+* M) (a b c : R) :
    (integral_septic a b c).map g = septic (g a) (g b) (g c) := by
  simp [integral_septic,septic]

theorem reduce_septic (hx : RootLabels a b c x)
    (ha : Reduces V a p) (hb : Reduces V b q) (hc : Reduces V c r) :
    ∃ z : Label → Resid V, (∀ i, Reduces V (x i) (z i)) ∧
      sevenPolynomial z = septic p q r := by
  obtain ⟨A,rfl,rfl⟩ := ha
  obtain ⟨B,rfl,rfl⟩ := hb
  obtain ⟨C',rfl,rfl⟩ := hc
  have hh (i : Label) : IsIntegral V (x i) := by
    refine ⟨integral_septic A B C',integral_septic_monic _ _ _,?_⟩
    rw [← eval_map,integral_septic_map]
    simpa [septic,f] using hx.roots i
  choose u hu using fun i => IsIntegrallyClosed.algebraMap_eq_of_integral (hh i)
  have he : (∏ i, (X-C (u i))) = integral_septic A B C' := by
    apply Polynomial.map_injective V.subtype Subtype.val_injective
    rw [integral_septic_map,← septic_product hx]
    have hu' (i) : V.subtype (u i) = x i := hu i
    simp [sevenPolynomial,pointsPolynomial,Polynomial.map_prod,hu']
  refine ⟨residue V ∘ u,fun i => ⟨u i,hu i,rfl⟩,?_⟩
  rw [← integral_septic_map,← he]
  simp [sevenPolynomial,pointsPolynomial,Polynomial.map_prod]

theorem labels_of_product (he : sevenPolynomial x = septic a b c)
    (hs : (septic a b c).Separable) : RootLabels a b c x := by
  rw [← he,sevenPolynomial,pointsPolynomial] at hs
  have hr (w : M) : f a b c w = 0 ↔ ∃ i, x i = w := by
    rw [← eval_septic,← he]
    simp only [sevenPolynomial,pointsPolynomial,map_prod,map_sub,aeval_X,aeval_C,
      prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  exact ⟨separable_prod_X_sub_C_iff.mp hs,fun i => (hr _).mpr ⟨i,rfl⟩,fun w => (hr w).mp⟩

theorem reduce_root_labels (hx : RootLabels a b c x)
    (ha : Reduces V a p) (hb : Reduces V b q) (hc : Reduces V c r)
    (hs : (septic p q r).Separable) :
    ∃ z : Label → Resid V, (∀ i, Reduces V (x i) (z i)) ∧ RootLabels p q r z := by
  obtain ⟨z,hz,he⟩ := reduce_septic hx ha hb hc
  exact ⟨z,hz,labels_of_product he hs⟩

end Septic.HasseWitt
