import Septic.WildShift
import Septic.WildStatement
import Septic.HasseTransversality

/-! Записка 56. Теорема 1 для всех поперечных рациональных пар записки 55 и произвольных ветвей башни. -/
namespace Septic.Wild
open HasseWitt IntermediateField IsLocalRing
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [CharZero Ω]
    [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K} [CharP (Resid W) 17]
    {a b c : Ω} {r : K} {x : Label → Ω} {U Z : Ratio3 W} {u₀ v₀ : Resid W}
    (hr : Reduces W r 2) (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (hu : U.Constant (IsLocalRing.residue W) u₀) (hz : Z.Constant (IsLocalRing.residue W) v₀)
    (huz : U.Nondegenerate Z (IsLocalRing.residue W) u₀ v₀)

include hr hi hx hu hz huz

theorem transverse_towers :
    ∃ (V : ValuationSubring Ω) (j : Resid W →+* Resid V), ExtendsPlace W V j ∧
      ∀ D : IntermediateField K Ω, D ≤ pairClosure K (U.atPoint a b c) (Z.atPoint a b c) →
        TowerResult D V a b c x ((3+2*r)/9) := by
  obtain ⟨s,rfl⟩ := residue_surjective (R:=W) u₀
  obtain ⟨t,rfl⟩ := residue_surjective (R:=W) v₀
  have he (i : W) : Reduces W (W.subtype i) (IsLocalRing.residue W i) := ⟨i,rfl,rfl⟩
  obtain ⟨V,j,hj,h⟩ := start_shift he (Frobenius.lambda_reduces hr) hi hx hu hz huz
  exact ⟨V,j,hj,fun D hD => (h D hD).result hx⟩

theorem theorem_one :
    let A := K⟮U.atPoint a b c,Z.atPoint a b c⟯
    ∃ (V : ValuationSubring Ω) (j : Resid W →+* Resid V), ExtendsPlace W V j ∧
      ∀ D : IntermediateField A Ω, FiniteDimensional A D →
        TowerResult (D.restrictScalars K) V a b c x ((3+2*r)/9) := by
  obtain ⟨V,j,hj,h⟩ := transverse_towers hr hi hx hu hz huz
  exact ⟨V,j,hj,fun D _ => h _ (le_algebraicClosure _ _ D)⟩

end Septic.Wild
