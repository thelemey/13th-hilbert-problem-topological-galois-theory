import Septic.FrobeniusPair
import Septic.ThreeQuadratics
import Septic.StageDegrees

/-! Записка 54. §4. Поле неупорядоченной пары имеет степень 21. Забывание порядка даёт нетривиальное квадратичное расширение. -/
namespace Septic.Frobenius
open Finset IntermediateField Module Equiv MulAction
open scoped Classical IntermediateField
variable {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z : Label → Y}
    {π : A7 ≃* (Y ≃ₐ[K] Y)} (hi : Function.Injective z)
    (he : ∀ g i, π g (z i) = z (g • i))

open Descent

noncomputable abbrev ordered (K : Type) [Field K] [Algebra K Y] (x y : Y) :=
  adjoin K ({x,y} : Set Y)

noncomputable abbrev unordered (K : Type) [Field K] [Algebra K Y] (x y : Y) :=
  adjoin K ({x+y,x*y} : Set Y)

theorem ordered_step (K : Type) [Field K] [Algebra K Y] (x y : Y) :
    unordered K x y ≤ ordered K x y ∧
    extensionDegree (unordered K x y) (ordered K x y) ∣ 2 := by
  let E := unordered K x y
  let D := ordered K x y
  have hx : x ∈ D := subset_adjoin K _ (by simp)
  have hy : y ∈ D := subset_adjoin K _ (by simp)
  have hu : x+y ∈ E := subset_adjoin K _ (by simp)
  have hv : x*y ∈ E := subset_adjoin K _ (by simp)
  have he : E ≤ D := by
    apply adjoin_le_iff.mpr
    rintro a (rfl|ha)
    · exact D.add_mem hx hy
    · exact (Set.mem_singleton_iff.mp ha).symm ▸ D.mul_mem hx hy
  have hh : QuadraticOver E x := by
    refine ⟨⟨-(x+y),E.neg_mem hu⟩,⟨x*y,hv⟩,?_⟩
    change x^2 + -(x+y)*x+x*y = 0
    ring
  have hd : D = enlarge E x := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) (enlarge_le he hx)
    have hx' := mem_enlarge E x
    have hy' : y ∈ enlarge E x := by
      simpa only [add_sub_cancel_left] using (enlarge E x).sub_mem (le_enlarge E x hu) hx'
    exact Set.insert_subset hx' (Set.singleton_subset_iff.mpr hy')
  refine ⟨he,?_⟩
  change extensionDegree E D ∣ 2
  rw [hd]
  exact hh.divides

include hi he

theorem swap_degree {i j : Label} (hij : i ≠ j) :
    extensionDegree (unordered K (z i) (z j)) (ordered K (z i) (z j)) = 2 := by
  obtain ⟨hle,hd⟩ := ordered_step K (z i) (z j)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hh|hh
  · have heq := eq_of_degree_one hle hh
    obtain ⟨g,hg,hg'⟩ := SevenRelations.two i j j i hij (Ne.symm hij)
    let E := unordered K (z i) (z j)
    have hf : (π g).toAlgHom.comp E.val = E.val := by
      apply adjoin_algHom_ext K
      rintro x (rfl|hx)
      · change π g (z i + z j) = z i + z j
        rw [map_add,he,he,hg,hg',add_comm]
      · obtain rfl := Set.mem_singleton_iff.mp hx
        change π g (z i * z j) = z i * z j
        rw [map_mul,he,he,hg,hg',mul_comm]
    have hm : z i ∈ E := heq.ge (show z i ∈ ordered K (z i) (z j) from
      subset_adjoin K _ (by simp))
    have ht : π g (z i) = z i := DFunLike.congr_fun hf (⟨_,hm⟩ : E)
    rw [he,hg] at ht
    exact (hij (hi ht.symm)).elim
  exact hh

theorem unordered_degree [IsGalois K Y] {i j : Label} (hij : i ≠ j) :
    finrank K (unordered K (z i) (z j)) = 21 := by
  have hl := (ordered_step K (z i) (z j)).1
  have hd := swap_degree hi he hij
  rw [degree_eq hl] at hd
  have hh := finrank_mul_finrank K (unordered K (z i) (z j)) (extendScalars hl)
  rw [hd] at hh
  have hr : finrank K (extendScalars hl) = 42 := pair_degree hi he hij
  rw [hr] at hh
  omega

end Septic.Frobenius
