import Septic.HasseRatioShift
import Septic.FrobeniusTransfer

/-! Записка 55. §§6–7. Теорема 4 для двух рациональных функций с целыми в данном месте числителями и знаменателями. Условия (7) записаны после умножения на знаменатели. -/
namespace Septic.HasseWitt
open IntermediateField IsLocalRing
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [CharZero Ω]
    [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K} [CharP (Resid W) 17]
    {a b c : Ω} {r : K} {x : Label → Ω} {U Z : Ratio3 W} {u₀ v₀ : Resid W}
    (hr : Reduces W r 2) (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (hu : U.Constant (IsLocalRing.residue W) u₀) (hz : Z.Constant (IsLocalRing.residue W) v₀)
    (huz : U.Nondegenerate Z (IsLocalRing.residue W) u₀ v₀)

noncomputable def Ratio3.atPoint (U : Ratio3 W) (a b c : Ω) : Ω :=
  U.value ((algebraMap K Ω).comp W.subtype) a b c

include hr hi hx hu hz huz

theorem transverse_conclusion {D : IntermediateField K Ω}
    (hD : D ≤ pairClosure K (U.atPoint a b c) (Z.atPoint a b c)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω ((3+2*r)/9)) := by
  obtain ⟨s,rfl⟩ := residue_surjective (R:=W) u₀
  obtain ⟨t,rfl⟩ := residue_surjective (R:=W) v₀
  have he (i : W) : Reduces W (W.subtype i) (IsLocalRing.residue W i) := ⟨i,rfl,rfl⟩
  exact Ratio3.transverse_shift he (Frobenius.lambda_reduces hr) hi hx hu hz huz hD

theorem transverse_theorem (D : IntermediateField K⟮U.atPoint a b c,Z.atPoint a b c⟯ Ω)
    [Algebra.IsAlgebraic K⟮U.atPoint a b c,Z.atPoint a b c⟯ D] :
    let B := orientedBase K a b c x
    let L := septicField K a b c x
    let E := B ⊔ D.restrictScalars K
    E ⊓ L.restrictScalars K = B ∧
      ∀ (i : Label) (w : Ω), w ∈ E⟮x i⟯ →
        Ninety.f (algebraMap K Ω ((3+2*r)/9)) w ∈ E → w ∈ E :=
  transverse_conclusion hr hi hx hu hz huz (D:=D.restrictScalars K) (le_algebraicClosure _ _ D)

end Septic.HasseWitt
