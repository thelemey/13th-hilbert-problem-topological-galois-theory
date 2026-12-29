import Septic.HasseRatioCenter
import Septic.HasseRatioTheorem

/-! Записка 55. §6. Поперечность при произвольных постоянных значениях. Перенос произвольного расширения D через перенос начала координат. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [CharZero Ω] [IsAlgClosed K] [IsAlgClosed Ω] {W : ValuationSubring K}
    [CharP (Resid W) 17] {f : R →+* K} {g : R →+* Resid W}
    {a b c : Ω} {U Z : Ratio3 R} {l : K} {x : Label → Ω} {D : IntermediateField K Ω}
    (hf : ∀ i, Reduces W (f i) (g i)) (hl : Reduces W l 14) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

omit [CharZero Ω] [IsAlgClosed Ω] in
theorem translate_pair (K : Type) [Field K] [Algebra K Ω] (u v : Ω) (r s : K) :
    K⟮u-algebraMap K Ω r,v-algebraMap K Ω s⟯ = K⟮u,v⟯ := by
  let L := K⟮u-algebraMap K Ω r,v-algebraMap K Ω s⟯
  apply le_antisymm
  · exact adjoin_le_iff.mpr (Set.insert_subset
      (sub_mem (mem_adjoin_pair_left K u v) (K⟮u,v⟯.algebraMap_mem r))
      (Set.singleton_subset_iff.mpr
        (sub_mem (mem_adjoin_pair_right K u v) (K⟮u,v⟯.algebraMap_mem s))))
  have hu := add_mem (show u-algebraMap K Ω r ∈ L from mem_adjoin_pair_left K _ (v-algebraMap K Ω s)) (L.algebraMap_mem r)
  have hv := add_mem (show v-algebraMap K Ω s ∈ L from mem_adjoin_pair_right K (u-algebraMap K Ω r) _) (L.algebraMap_mem s)
  rw [sub_add_cancel] at hu hv
  exact adjoin_le_iff.mpr (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))

namespace Ratio3

def Constant (U : Ratio3 R) (g : R →+* K) (z : K) : Prop :=
  onCurve g U.num = Polynomial.C z * onCurve g U.den ∧ onCurve g U.den ≠ 0

noncomputable def slope (U : Ratio3 R) (g : R →+* K) (z : K) (i : Fin 3) : Polynomial K :=
  onCurve g (pderiv i U.num) - Polynomial.C z * onCurve g (pderiv i U.den)

def Nondegenerate (U Z : Ratio3 R) (g : R →+* K) (r s : K) : Prop :=
  U.slope g r 1 * Z.slope g s 2 - U.slope g r 2 * Z.slope g s 1 ≠ 0

omit [CharZero K] [IsAlgClosed K] [CharP (Resid W) 17] in
theorem Nondegenerate.centered {r s : R} (h : U.Nondegenerate Z g (g r) (g s)) :
    (U.center r).Transverse (Z.center s) g := by
  unfold Transverse
  rw [center_entry,center_entry,center_entry,center_entry]
  exact h

include hf hl hi hx in
theorem transverse_shift {r s : R} (hu : U.Constant g (g r)) (hz : Z.Constant g (g s))
    (huz : U.Nondegenerate Z g (g r) (g s))
    (hD : let e := (algebraMap K Ω).comp f
          D ≤ pairClosure K (U.value e a b c) (Z.value e a b c)) :
    Conclusion a b c x (orientedBase K a b c x ⊔ D) (algebraMap K Ω l) := by
  apply transverse_zero hf hl hi hx (center_vanishes hu.1 hu.2)
    (center_vanishes hz.1 hz.2) huz.centered
  dsimp only
  rw [center_value (generic_nonzero hf hi hu.2),center_value (generic_nonzero hf hi hz.2)]
  intro y hy
  apply pair_algebraic.mpr
  rw [RingHom.comp_apply,RingHom.comp_apply,translate_pair]
  exact pair_algebraic.mp (hD hy)

end Ratio3

end Septic.HasseWitt
