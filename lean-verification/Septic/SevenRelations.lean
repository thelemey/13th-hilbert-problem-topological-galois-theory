import Septic.Triples
import Mathlib.Tactic.Abel

/-! Записка 49, §§5–7. Две чётные перестановки с одной общей
подвижной меткой выделяют из соотношения одну разность. Достаточна
инвариантность ядра, действие на всём целевом пространстве не нужно. -/
namespace Septic
open MulAction
namespace SevenRelations
variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]

def s : A7 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide),neg_mul_neg,one_mul]⟩

def t : A7 :=
  ⟨Equiv.swap 0 4 * Equiv.swap 5 6, by
    rw [Equiv.Perm.mem_alternatingGroup,map_mul,Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide),neg_mul_neg,one_mul]⟩

theorem two (i j a b : Label) (h : i ≠ j) (h' : a ≠ b) :
    ∃ g : A7, g • i = a ∧ g • j = b := by
  have ht : IsMultiplyPretransitive A7 Label 2 := by
    letI := AlternatingGroup.isMultiplyPretransitive Label
    exact isMultiplyPretransitive_of_le (n := Nat.card Label - 2)
      (by simp [Label]) (Nat.sub_le _ _)
  exact is_two_pretransitive_iff.mp ht h h'

def Respects (F : Type*) [Ring F] [Module F V] (v : Label → V) : Prop :=
  ∀ c : Label → F, ∑ i, c i • v i = 0 →
    ∀ g : A7, ∑ i, c i • v (g • i) = 0

theorem isolate (v : Label → V) (c : Label → F)
    (h : ∀ g : A7, ∑ i, c i • v (g • i) = 0) :
    (c 0 - c 1) • (v 0 - v 4) = 0 := by
  let L (g : A7) := ∑ i, c i • v (g • i)
  have he : (c 0 - c 1) • (v 0 - v 4) = L 1 - L s - L t + L (t*s) := by
    have hu (g : A7) : L g =
        c 0 • v (g • 0) + c 1 • v (g • 1) + c 2 • v (g • 2) +
        c 3 • v (g • 3) + c 4 • v (g • 4) + c 5 • v (g • 5) + c 6 • v (g • 6) := by
      simp [L,Label,Fin.sum_univ_succ,add_assoc]
    rw [hu,hu,hu,hu,sub_smul,smul_sub,smul_sub]
    simp only [one_smul,mul_smul]
    have hs : ∀ i : Fin 7, s • i = ![1,0,3,2,4,5,6] i := by decide
    have ht : ∀ i : Fin 7, t • i = ![4,1,2,3,0,6,5] i := by decide
    simp [hs,ht]
    abel
  rw [he,show L 1 = 0 from h _,show L s = 0 from h _,show L t = 0 from h _,
    show L (t*s) = 0 from h _]
  simp

theorem independent_of_tests {v : Label → V} (hr : Respects F v)
    (hd : ∃ a b, a ≠ b ∧ ∀ z : F, z • (v a-v b) = 0 → z = 0)
    (hs : ∀ z : F, z • ∑ i, v i = 0 → z = 0) : LinearIndependent F v := by
  obtain ⟨a,b,hab,hdiff⟩ := hd
  obtain ⟨g,hg,hg'⟩ := two 0 4 a b (by decide) hab
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hconst (j : Label) : c j = c 0 := by
    by_cases hj : j = 0
    · rw [hj]
    obtain ⟨u,hu,hu'⟩ := two 0 1 j 0 (by decide) hj
    have he (r : A7) : ∑ i, c (u • i) • v (g • (r • i)) = 0 := by
      have hh := hr c hc (g*r*u⁻¹)
      rw [← Equiv.sum_comp (MulAction.toPerm u)] at hh
      simpa only [MulAction.toPerm_apply,mul_smul,inv_smul_smul] using hh
    have h := isolate (fun i => v (g • i)) (fun i => c (u • i)) he
    dsimp only at h
    rw [hu,hu',hg,hg'] at h
    exact sub_eq_zero.mp (hdiff _ h)
  simp_rw [hconst,← Finset.smul_sum] at hc
  exact fun j => (hconst j).trans (hs _ hc)

theorem independent {F : Type*} [Field F] [Module F V] {v : Label → V} (hr : Respects F v)
    (hd : ∃ a b, v a ≠ v b) (hs : ∑ i, v i ≠ 0) : LinearIndependent F v := by
  obtain ⟨a,b,hab⟩ := hd
  exact independent_of_tests hr
    ⟨a,b,fun h => hab (congrArg v h),fun _ h =>
      (smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab)⟩
    (fun _ h => (smul_eq_zero.mp h).resolve_right hs)

end SevenRelations
end Septic
