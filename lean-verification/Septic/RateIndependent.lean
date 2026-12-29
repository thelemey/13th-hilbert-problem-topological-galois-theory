import Septic.LogarithmicForm
import Septic.EmbeddingSpeed
import Septic.FourteenOrbits

/-! Записка 49, §7. Порождение разностями сопряжений
влечёт линейную независимость инвариантных дифференциалов. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

open Density Deformation IntermediateField
variable {ι : Type} [Fintype ι] {W : ι → WeierstrassCurve F}

theorem map_rate (d : Derivation F M M) (σ : M →ₐ[F] M) (c : M)
    (hc : ∀ x, d (σ x) = c*σ (d x)) {V : WeierstrassCurve F} (P : Points V M) :
    rate d (Point.map σ P) = c*σ (rate d P) := by
  cases P with
  | zero => change (0:M) = c*σ 0; rw [map_zero,mul_zero]
  | @some x y h =>
    change d (σ x)/σ y = c*σ (d x/y)
    rw [hc,map_div₀,mul_div_assoc]

noncomputable def testForm {d : Derivation F M M}
    (h : ∀ i, Fixed d ((W i).baseChange M)) (a : ι → F) : Family W M →+ M where
  toFun P := ∑ i, a i • rate d (P i)
  map_zero' := by
    apply Finset.sum_eq_zero
    intro i _
    exact smul_zero _
  map_add' P Q := by
    simp only [Pi.add_apply,fun i => (h i).add,smul_add,Finset.sum_add_distrib]

variable [CharZero M] [IsAlgClosed M]

theorem rate_independent (ht : Algebra.trdeg F M = 1)
    {d : Derivation F M M} (hd : d ≠ 0) (h : ∀ i, Fixed d ((W i).baseChange M))
    (hn : ∀ i, ∃ T : Points (W i) M, rate d T ≠ 0)
    {X : Family W M} (hg : Generates X) :
    LinearIndependent F (fun i => rate d (X i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let f := testForm h a
  have he : f X = 0 := ha
  have hk : ⊤ ≤ f.ker := by
    rw [← show AddSubgroup.closure (Set.range fun σ : M →ₐ[F] M => act W σ X - X) = ⊤ from hg]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨σ,rfl⟩
    change f (act W σ X-X) = 0
    rw [map_sub,he,sub_zero]
    obtain ⟨c,hc⟩ := common_factor ht hd σ
    change ∑ j, a j • rate d (Point.map σ (X j)) = 0
    have hh := congrArg (fun z => c*σ z) ha
    simp only [map_sum,map_zero,mul_zero,Finset.mul_sum] at hh
    apply Eq.trans _ hh
    apply Finset.sum_congr rfl
    intro j _
    rw [map_rate d σ c hc,Algebra.smul_def,Algebra.smul_def,mul_left_comm,map_mul,σ.commutes]
  obtain ⟨T,hT⟩ := hn i
  have hz : f (singlePoint W M i T) = 0 := hk (show singlePoint W M i T ∈
    (⊤ : AddSubgroup (Family W M)) from trivial)
  change ∑ j, a j • rate d (singlePoint W M i T j) = 0 at hz
  rw [Finset.sum_eq_single i] at hz
  · have hh : singlePoint W M i T i = T := by simp [singlePoint,axisHom]
    rw [hh] at hz
    exact (smul_eq_zero.mp hz).resolve_right hT
  · intro j _ hj
    have hh : singlePoint W M i T j = 0 := by simp [singlePoint,axisHom,hj]
    rw [hh]
    exact smul_zero _
  · simp

end Septic.InvariantForm
