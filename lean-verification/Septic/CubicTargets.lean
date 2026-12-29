import Septic.PencilDirections
import Septic.TargetChange

/-! Записка 50. Лемма 2. Если в пучке есть обратимая матрица, различных диаграмм не больше трёх. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {U W A : Form M}
open Module Submodule Polynomial

theorem in_kernel {B : Presentation M} (h : B.Through t u) :
    B.matrix ∈ LinearMap.ker (conditions t u) := LinearMap.mem_ker.mpr (funext h.points)

theorem at_most_three (ht : Function.Injective t) (hu : Function.Injective u) (h : NoSix t u)
    (hW : W ∈ LinearMap.ker (conditions t u)) (hw : determinant W ≠ 0)
    {n : ℕ} (B : Fin n → Presentation M) (hb : ∀ i, (B i).Through t u)
    (hd : ∀ i j, (B i).SameTarget (B j) → i = j) : n ≤ 3 := by
  by_cases hn : 0 < n
  · let i₀ : Fin n := ⟨0,hn⟩
    let U := (B i₀).matrix
    have hc : (cubic U W) ≠ 0 := by
      intro he
      have hh := cubic_degree U W hw
      rw [he,natDegree_zero] at hh
      omega
    choose z hz hs using fun i => singular_root ht hu h (in_kernel (hb i₀)) hW
      (hb i₀).nonzero (B i₀).determinant_zero hw (in_kernel (hb i))
        (hb i).nonzero (B i).determinant_zero
    have hi : Function.Injective z := by
      intro i j he
      apply hd i j
      apply (Presentation.target_iff (hb j)).mpr
      have hu := hs i
      rw [he] at hu
      exact hu.trans (hs j).symm
    have hl : (univ.image z) ⊆ (cubic U W).roots.toFinset := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((mem_roots hc).mpr (hz i))
    have hh := (card_le_card hl).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,cubic_degree _ _ hw] at hh
    exact hh
  omega

end Septic.Descent
