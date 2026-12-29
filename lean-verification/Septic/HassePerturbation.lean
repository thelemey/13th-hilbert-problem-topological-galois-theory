import Septic.HassePolynomialPair
import Septic.HasseQuadraticPlace

/-! Записка 55. §1. Теорема 1 с возмущениями 17R и 17S любых степеней и произвольным алгебраическим расширением поля пары. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [CharZero Ω]
    [IsAlgClosed K] [IsAlgClosed Ω] {a b c : Ω} {r : K} {x : Label → Ω}
    (hr : r^2 = 21) (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)

noncomputable def intValue (P : Tri ℤ) (a b c : Ω) : Ω := atThree (Int.castRingHom Ω) a b c P

include hr hi hx

theorem perturbation_conclusion (R S : Tri ℤ) {D : IntermediateField K Ω}
    (hD : D ≤ pairClosure K (b-a+17*intValue R a b c) (c-a^6+17*intValue S a b c)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω ((3+2*r)/9)) := by
  obtain ⟨W,h17,_,hl,_⟩ := quadratic_place hr
  letI := h17
  let P : Tri ℤ := X 1 - X 0 + C 17 * R
  let Q : Tri ℤ := X 2 - X 0^6 + C 17 * S
  let f := Int.castRingHom K
  let g := Int.castRingHom (Resid W)
  have he (n : ℤ) : Reduces W (f n) (g n) :=
    ⟨n,map_intCast W.subtype n,map_intCast (IsLocalRing.residue W) n⟩
  have hC : (17:Tri (Resid W)) = 0 := by
    rw [← map_ofNat (C : Resid W →+* Tri (Resid W)) 17,Frobenius.seventeen_eq_zero (Resid W),map_zero]
  have hp : MvPolynomial.map g P = X 1 - X 0 := by
    simp [P,hC]
  have hq : MvPolynomial.map g Q = X 2 - X 0^6 := by
    simp [Q,hC]
  apply polynomial_conclusion he hl hi hx hp hq
  have hh : (algebraMap K Ω).comp f = Int.castRingHom Ω := Subsingleton.elim _ _
  simpa only [hh,P,Q,map_add,map_sub,map_mul,map_pow,atThree_X,atThree_C,map_ofNat,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,intValue] using hD

theorem perturbation_theorem (R S : Tri ℤ)
    (D : IntermediateField K⟮b-a+17*intValue R a b c,c-a^6+17*intValue S a b c⟯ Ω)
    [Algebra.IsAlgebraic K⟮b-a+17*intValue R a b c,c-a^6+17*intValue S a b c⟯ D] :
    let B := orientedBase K a b c x
    let L := septicField K a b c x
    let E := B ⊔ D.restrictScalars K
    E ⊓ L.restrictScalars K = B ∧
      ∀ (i : Label) (w : Ω), w ∈ E⟮x i⟯ →
        Ninety.f (algebraMap K Ω ((3+2*r)/9)) w ∈ E → w ∈ E :=
  perturbation_conclusion hr hi hx R S (D:=D.restrictScalars K) (le_algebraicClosure _ _ D)

end Septic.HasseWitt
