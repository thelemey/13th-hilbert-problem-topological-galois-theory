import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-! Записка 37, §§8–9, конструкция в лемме 4.
Коэффициенты в коммутативном кольце, в частности в ℤ. -/
namespace Septic.SymplecticProjector
variable {R E ι : Type} [CommRing R] [AddCommGroup E] [Module R E]
    [Fintype ι] (B : E →ₗ[R] E →ₗ[R] R) (a b : ι → E)

def proj : Module.End R E := ∑ i,
  ((B.flip (b i)).smulRight (a i) - (B.flip (a i)).smulRight (b i))

theorem proj_apply (x : E) :
    proj B a b x = ∑ i, (B x (b i) • a i - B x (a i) • b i) := by
  simp only [proj,LinearMap.sum_apply,LinearMap.sub_apply,
    LinearMap.smulRight_apply,LinearMap.flip_apply]

variable [DecidableEq ι]

structure Pairs : Prop where
  aa : ∀ i j, B (a i) (a j) = 0
  bb : ∀ i j, B (b i) (b j) = 0
  ab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0
  ba : ∀ i j, B (b i) (a j) = if i = j then -1 else 0

variable {B a b} (h : Pairs B a b)
include h

theorem fix_a (i : ι) : proj B a b (a i) = a i := by
  rw [proj_apply,Finset.sum_eq_single i]
  · simp [h.ab,h.aa]
  · intro j _ hj
    simp [h.ab,h.aa,Ne.symm hj]
  simp

theorem fix_b (i : ι) : proj B a b (b i) = b i := by
  rw [proj_apply,Finset.sum_eq_single i]
  · simp [h.ba,h.bb]
  · intro j _ hj
    simp [h.ba,h.bb,Ne.symm hj]
  simp

theorem idempotent (x : E) : proj B a b (proj B a b x) = proj B a b x := by
  rw [proj_apply B a b x,map_sum]
  simp only [map_sub,map_smul,fix_a h,fix_b h]

theorem range_eq : LinearMap.range (proj B a b) =
    Submodule.span R (Set.range a ∪ Set.range b) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [proj_apply]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i,rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i,rfl⟩)))
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨a i,fix_a h i⟩
  exact ⟨b i,fix_b h i⟩

omit h [DecidableEq ι] in
theorem equivariant (g : Module.End R E) (σ : Equiv.Perm ι)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (ha : ∀ i, g (a i) = a (σ i)) (hb : ∀ i, g (b i) = b (σ i))
    (x : E) : g (proj B a b x) = proj B a b (g x) := by
  rw [proj_apply,proj_apply,map_sum,← Equiv.sum_comp σ
    (fun i => B (g x) (b i) • a i - B (g x) (a i) • b i)]
  simp only [map_sub,map_smul,← ha,← hb,hg]

end Septic.SymplecticProjector

/-! Записка 37, §9, лемма 5. Убывание нормы при чередовании
двух ортогональных проекторов. -/
namespace Septic.LatticeProjection
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q : Module.End ℝ E}

structure Orthogonal (P : Module.End ℝ E) : Prop where
  idem : ∀ x, P (P x) = P x
  symm : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ

theorem Orthogonal.pythagoras (hP : Orthogonal P) (x : E) :
    ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  have he : ⟪x,P x⟫_ℝ = ‖P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hP.symm, hP.idem]
  rw [← real_inner_self_eq_norm_sq,inner_sub_sub_self,real_inner_comm x (P x),
    he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem Orthogonal.decreases (hP : Orthogonal P) {x : E} (h : P x ≠ x) :
    ‖P x‖ < ‖x‖ := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))
  rw [hP.pythagoras] at hn
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) (sub_pos.mp hn)

def Bad (P Q : Module.End ℝ E) (x : E) : Prop := P x = x ∧ P (Q x) ≠ Q x

theorem flip (hP : Orthogonal P) (hQ : Orthogonal Q) {x : E} (hx : Bad P Q x) :
    Bad Q P (Q x) ∧ ‖Q x‖ < ‖x‖ := by
  have hne : Q x ≠ x := fun he => hx.2 (by rw [he,hx.1])
  refine ⟨⟨hQ.idem x,?_⟩,hQ.decreases hne⟩
  intro he
  have hh : ‖Q x‖ ^ 2 = ‖P (Q x)‖ ^ 2 := by
    calc
      _ = ⟪x,Q x⟫_ℝ := by rw [← real_inner_self_eq_norm_sq,hQ.symm,hQ.idem]
      _ = ⟪x,P (Q x)⟫_ℝ := by rw [← hP.symm,hx.1]
      _ = ⟪Q x,P (Q x)⟫_ℝ := by rw [hQ.symm,he]
      _ = _ := by rw [← real_inner_self_eq_norm_sq,hP.symm,hP.idem]
  have h := hP.decreases hx.2
  exact (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).ne hh.symm

end Septic.LatticeProjection

/-! Записка 37, §9, лемма 5. В дискретной подгруппе
ограниченная последовательность строгих уменьшений нормы конечна. -/
namespace Septic.LatticeProjection
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : Module.End ℝ E}
    {L : Submodule ℤ E} [DiscreteTopology L]

theorem no_bad (hP : Orthogonal P) (hQ : Orthogonal Q)
    (p : ∀ x ∈ L, P x ∈ L) (q : ∀ x ∈ L, Q x ∈ L)
    {x : E} (hx : x ∈ L) : ¬ Bad P Q x := by
  intro h
  let S := {y : E | ‖y‖ ≤ ‖x‖ ∧ y ∈ L ∧ (Bad P Q y ∨ Bad Q P y)}
  have hf : S.Finite := by
    have hc : Set.Finite (Metric.closedBall 0 ‖x‖ ∩ (L : Set E)) := by
      change ((_ : Set E) ∩ L.toAddSubgroup).Finite
      have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
      exact Metric.finite_isBounded_inter_isClosed Metric.isBounded_closedBall inferInstance
    exact hc.subset fun y hy => ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.1),hy.2.1⟩
  obtain ⟨y,⟨hy,hl,hb⟩,hm⟩ := Set.exists_min_image S (fun z => ‖z‖) hf
    ⟨x,le_rfl,hx,Or.inl h⟩
  rcases hb with hb|hb
  · obtain ⟨h',lt⟩ := flip hP hQ hb
    exact lt.not_ge (hm _ ⟨lt.le.trans hy,q y hl,Or.inr h'⟩)
  obtain ⟨h',lt⟩ := flip hQ hP hb
  exact lt.not_ge (hm _ ⟨lt.le.trans hy,p y hl,Or.inl h'⟩)

theorem commute (hP : Orthogonal P) (hQ : Orthogonal Q)
    (p : ∀ x ∈ L, P x ∈ L) (q : ∀ x ∈ L, Q x ∈ L)
    (hL : Submodule.span ℝ (L : Set E) = ⊤) : Commute P Q := by
  have he : P.comp (Q.comp P) = Q.comp P := by
    apply LinearMap.ext_on hL
    intro x hx
    by_contra hn
    exact no_bad hP hQ p q (p x hx) ⟨hP.idem x,hn⟩
  have hh (x : E) : P (Q (P x)) = Q (P x) := LinearMap.congr_fun he x
  change P * Q = Q * P
  apply LinearMap.ext
  intro x
  change P (Q x) = Q (P x)
  apply ext_inner_right ℝ
  intro z
  calc
    _ = ⟪x,Q (P z)⟫_ℝ := by rw [hP.symm,hQ.symm]
    _ = ⟪x,P (Q (P z))⟫_ℝ := by rw [hh]
    _ = ⟪P (Q (P x)),z⟫_ℝ := by rw [hP.symm,hQ.symm,hP.symm]
    _ = _ := by rw [hh]

end Septic.LatticeProjection
