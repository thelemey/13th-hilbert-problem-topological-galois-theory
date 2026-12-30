import Septic.MotionsProjectiveQuotient
import Septic.MotionsOrbitRatios

/-! Записка 61. §6. Однородная запись многочлена в координатах стандартной аффинной карты. -/
namespace Septic.Motions
open Finset MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {n a b : ℕ} {i : Fin n} {G : Subgroup (Equiv.Perm (Fin n))}
    {P Q : MvPolynomial (Fin n) k} {S : Finset (MvPolynomial (Fin n) k)}
variable {T : Finset (MvPolynomial (Fin n) k)} {t e r D : ℕ}
variable {M : Type} [Field M] [Algebra k M] {x y : Fin n → M}
variable {B : Finset (MvPolynomial T k)} {p : T}

theorem chart_polynomial {J : Type} (p : J) (Q : MvPolynomial J k) :
    ∃ (r : ℕ) (R : MvPolynomial J k), R.IsHomogeneous r ∧
      ∀ (M : Type) [Field M] [Algebra k M] (u : J → M), u p ≠ 0 →
        aeval (fun l => u l/u p) Q * (u p)^r = aeval u R := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,C a,isHomogeneous_C _ _,fun _ _ _ _ _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨a,A,ha,hA⟩ := hp
    obtain ⟨b,B,hb,hB⟩ := hq
    have hh (m : ℕ) : IsHomogeneous ((X p : MvPolynomial J k)^m) m := by
      simpa only [one_mul] using (isHomogeneous_X k p).pow m
    refine ⟨a+b,A*X p^b+B*X p^a,(ha.mul (hh b)).add (by
      rw [add_comm]; exact hb.mul (hh a)),?_⟩
    intro M _ _ u hu
    rw [map_add,add_mul,map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,← hA M u hu,← hB M u hu,
      pow_add]
    ring
  | mul_X P j hp =>
    obtain ⟨a,A,ha,hA⟩ := hp
    refine ⟨a+1,A*X j,ha.mul (isHomogeneous_X _ _),?_⟩
    intro M _ _ u hu
    rw [map_mul,aeval_X,map_mul,aeval_X,← hA M u hu,pow_succ]
    field_simp

theorem chart_fraction {Q : MvPolynomial T k} (hq : Q.IsHomogeneous r)
    (x : Fin n → M) (p : T) :
    aeval (orbitRatios x p) Q =
      aeval x (aeval (fun t : T => t.val) Q) / orbitValues T x p ^ r := by
  rw [eval_orbit_comp]
  unfold orbitRatios
  simp only [div_eq_inv_mul,scale_form hq,inv_pow]

end Septic.Motions
