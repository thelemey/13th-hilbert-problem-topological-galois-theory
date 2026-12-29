import Septic.StableFamily

/-! Записка 49, §7. Выделение одной координаты-цели.
Собственная инвариантная подгруппа даёт ненулевую сумму
естественных гомоморфизмов групп по модулю постоянных. -/
namespace Septic.Density
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist Deformation
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} [IsAlgClosed M]

def NoFixed (W : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] : Prop :=
  ∀ Y : Points W M, (∀ σ : M →ₐ[F] M, δ W M (Point.map σ Y) = δ W M Y) → δ W M Y = 0

theorem no_fixed [CharZero F] [CharZero M] (hd : Algebra.trdeg F M = 1)
    (hf : algebraicClosure F M = ⊥) {p : F} (hp : p ≠ 0) (hp' : p ≠ 1728) :
    NoFixed (model p) M := by
  intro Y hy
  by_contra hn
  have hm : Moves F Y := by
    by_contra h
    exact hn ((variations_zero hd hf _).mpr h)
  have ht := model_multiple hd hf hp hp' hm (show (2 : ℕ) ≠ 0 by decide)
  rw [two_smul] at ht
  obtain ⟨σ,hσ⟩ := point_conjugacy hd hm ht
  have he := hy σ
  rw [hσ,map_add,add_eq_left] at he
  exact hn he

def Relation (X : Family W M) (j : ι) (c : (i : ι) → Points (W i) M →+ VariationSpace (W j) M)
    [Fintype ι] : Prop := (∀ i, ModMap (c i)) ∧ ∑ i, c i (X i) = 0

theorem Stable.relation [Fintype ι] (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {H : AddSubgroup (Family W M)} (h : Stable H) (hn : H ≠ ⊤)
    (j : ι) (he : ∀ x, ∃ y, x - singlePoint W M j y ∈ H)
    (hfix : NoFixed (W j) M) {X : Family W M}
    (hx : ∀ σ : M →ₐ[F] M, act W σ X - X ∈ H) :
    ∃ c, Relation X j c ∧ ¬ ∀ i, c i = 0 := by
  obtain ⟨f,hh⟩ := detect H _ _ he (h.kernel hd hf hn j he)
  have hz (x) : f x = 0 ↔ x ∈ H := by simpa using hh x 0
  have hu (x) : ∃ y, δ (W j) M y = f x := by
    obtain ⟨y,hy⟩ := he x
    exact ⟨y,((hh x y).mpr hy).symm⟩
  have ht (x y) (hy : δ (W j) M y = f x) (σ : M →ₐ[F] M) :
      δ (W j) M (Point.map σ y) = f (act W σ x) := by
    have hr := h.invariant σ _ ((hh x y).mp hy.symm)
    rw [map_sub,act_single] at hr
    exact ((hh _ _).mpr hr).symm
  let c (i) := f.comp (singlePoint W M i)
  have hs (x : Family W M) : ∑ i, c i (x i) = f x := by
    simp only [c,AddMonoidHom.comp_apply,← map_sum]
    exact congrArg f (Finset.univ_sum_single x)
  refine ⟨c,⟨?_,?_⟩,?_⟩
  · intro i
    constructor
    · exact fun P hp => (hz _).mpr (h.constants i P hp)
    · exact fun P => hu (singlePoint W M i P)
    · intro P Y hy σ
      have ha := ht _ _ hy σ
      change _ = f (act W σ (singlePoint W M i P)) at ha
      rw [act_single] at ha
      exact ha
  · rw [hs]
    obtain ⟨Y,hY⟩ := hu X
    rw [← hY]
    apply hfix
    intro σ
    rw [ht _ _ hY,hY]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (hz _).mpr (hx σ))
  · intro hzero
    apply hn
    apply top_unique
    intro x _
    rw [← hz,← hs]
    simp [hzero]

end Septic.Density
