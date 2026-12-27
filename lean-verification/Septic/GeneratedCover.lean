import Septic.CubicGenus
import Septic.RadicalDegree
import Septic.TwoExternal

/-! Записка 47. Уравнение y²=f(x) в поле, порождённом x,y,
при трансцендентном x даёт поле функций степени не больше двух
над рациональным полем F(x). -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

def PairGenerates (F : Type) [Field F] [Algebra F M] (x y : M) :=
  ∀ D : IntermediateField F M, x ∈ D → y ∈ D → D = ⊤

theorem pair_generates_iff : PairGenerates F x y ↔ adjoin F ({x,y} : Set M) = ⊤ := by
  constructor
  · intro h
    exact h _ (subset_adjoin F _ (by simp)) (subset_adjoin F _ (by simp))
  · intro h D hx hy
    apply top_unique
    rw [← h]
    rw [adjoin_le_iff]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)

theorem algebraic_top {K N : Type} [Field K] [Field N] [Algebra K N]
    (D : IntermediateField K N) [FiniteDimensional K D] (he : D = ⊤) :
    Algebra.IsAlgebraic K N := by
  constructor
  intro u
  have hu : u ∈ D := by rw [he]; trivial
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨u,hu⟩ : D)).algHom D.val

theorem quadratic_curve (hg : PairGenerates F x y) (hx : Transcendental F x)
    (hy : y^2 ∈ F⟮x⟯) : CurveField F M ∧ Module.finrank F⟮x⟯ M ≤ 2 := by
  let K := F⟮x⟯
  have ht : K⟮y⟯ = ⊤ := by
    have hh := hg (K⟮y⟯.restrictScalars F) (K⟮y⟯.algebraMap_mem
      (⟨x,mem_adjoin_simple_self F x⟩ : K)) (mem_adjoin_simple_self K y)
    exact top_unique fun a _ => show a ∈ K⟮y⟯.restrictScalars F by rw [hh]; trivial
  obtain ⟨hd,hb⟩ := radical_simple (b := (⟨y^2,hy⟩ : K)) (u := y) rfl
  rw [ht,IntermediateField.finrank_top'] at hb
  haveI : Algebra.IsAlgebraic K M := algebraic_top K⟮y⟯ ht
  refine ⟨⟨?_,?_⟩,hb⟩
  · rw [← pair_generates_iff.mp hg]
    exact fg_adjoin_of_finite (by simp)
  · rw [trdeg_step_external hx,trdeg_eq_zero_iff.mpr this,add_zero]

theorem CubicCover.generated [CharZero M] [IsAlgClosed F] (h : CubicCover x y s a b c)
    (hg : PairGenerates F x y) : CurveField F M ∧ gapGenus F M = 1 := by
  let K := F⟮x⟯
  have he (u : F) : layerValue x u ∈ K := K.sub_mem (K.algebraMap_mem u)
    (mem_adjoin_simple_self F x)
  have hy : y^2 ∈ K := by
    rw [h.equation]
    exact K.mul_mem (K.mul_mem (K.mul_mem (K.algebraMap_mem s) (he a)) (he b)) (he c)
  obtain ⟨hc,hb⟩ := quadratic_curve hg h.parameter hy
  exact ⟨hc,h.genus hc hb⟩

end Septic.Diagram
