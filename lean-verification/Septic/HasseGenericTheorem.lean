import Septic.HasseGenericSpecialization
import Septic.HassePolynomialPair

/-! Записка 55. §7. Последнее утверждение записки. Любые полные степени m ≥ 1 и n ≥ 6, все коэффициенты совместно алгебраически независимы над ℚ. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [CharZero Ω]
    [IsAlgClosed K] [IsAlgClosed Ω] {a b c : Ω} {r : K} {x : Label → Ω}
    (hr : r^2 = 21) (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    {P Q : Tri K} (hp : 1 ≤ P.totalDegree) (hq : 6 ≤ Q.totalDegree)
    (hy : AlgebraicIndependent ℚ (pairCoefficients P Q P.totalDegree Q.totalDegree))

include hr hi hx hp hq hy

theorem generic_conclusion {D : IntermediateField K Ω}
    (hD : D ≤ pairClosure K (aeval ![a,b,c] P) (aeval ![a,b,c] Q)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω ((3+2*r)/9)) := by
  obtain ⟨W,U,Z,h17,_,hl,hu,hz,hu',hz'⟩ := generic_specialization hr hp hq hy
  letI := h17
  have he (i : W) : Reduces W (W.subtype i) (IsLocalRing.residue W i) := ⟨i,rfl,rfl⟩
  apply polynomial_conclusion he hl hi hx hu' hz'
  have hm (T : Tri W) :
      atThree ((algebraMap K Ω).comp W.subtype) a b c T =
        aeval ![a,b,c] (MvPolynomial.map W.subtype T) :=
    (eval₂Hom_map_hom W.subtype _ (algebraMap K Ω) T).symm
  dsimp only
  rw [hm,hm,hu,hz]
  exact hD

theorem generic_theorem
    (D : IntermediateField K⟮aeval ![a,b,c] P,aeval ![a,b,c] Q⟯ Ω)
    [Algebra.IsAlgebraic K⟮aeval ![a,b,c] P,aeval ![a,b,c] Q⟯ D] :
    let B := orientedBase K a b c x
    let L := septicField K a b c x
    let E := B ⊔ D.restrictScalars K
    E ⊓ L.restrictScalars K = B ∧
      ∀ (i : Label) (w : Ω), w ∈ E⟮x i⟯ →
        Ninety.f (algebraMap K Ω ((3+2*r)/9)) w ∈ E → w ∈ E :=
  generic_conclusion hr hi hx hp hq hy (D:=D.restrictScalars K) (le_algebraicClosure _ _ D)

end Septic.HasseWitt
