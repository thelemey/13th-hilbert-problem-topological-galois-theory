import Septic.TorusHull
import Septic.TorusNormalBound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 57. §2. Необходимость и достаточность неравенства для явного семейства при любом объемлющем поле. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}

include hi hy

theorem lower_identified {E K : IntermediateField k Ω} (hK : K = generated k x)
    (hd : FiniteDimensional K Ω) (hg : IsGalois K Ω) (h : Route K E u)
    (hl : ∀ i, y i ∈ E) : n ≤ u.sum := by
  subst K
  exact normal_bound hi hy ⟨E,h,adjoin_le_iff.mpr (Set.range_subset_iff.mpr hl)⟩

theorem lower_closed [IsAlgClosed Ω] (h : Dominates (generated k x) (generated k y) u) :
    n ≤ u.sum := by
  obtain ⟨E,ht,he⟩ := h
  obtain ⟨M,hl,hd,hg⟩ := ht.hull
  let X (i) : M := ⟨x i,hl (ht.le (inside k x i).property)⟩
  let Y (i) : M := ⟨y i,hl (he (inside k y i).property)⟩
  have ha : AlgebraicIndependent k X := AlgebraicIndependent.of_comp M.val hi
  have hb (i) : Y i ^ 2 = X i := Subtype.ext (hy i)
  have hh : restrict (ht.le.trans hl) = generated k X := generated_within x _
  exact lower_identified ha hb hh hd hg (ht.within hl)
    (fun i => (mem_restrict hl _).mpr (he (inside k y i).property))

theorem lower (h : Dominates (generated k x) (generated k y) u) : n ≤ u.sum := by
  let M := AlgebraicClosure Ω
  let j := IsScalarTower.toAlgHom k Ω M
  have ha := (j.algebraicIndependent_iff j.injective).mpr hi
  have hb (i) : (j ∘ y) i ^ 2 = (j ∘ x) i := by
    simp only [Function.comp_apply,← map_pow,hy]
  obtain ⟨E,ht,he⟩ := h
  have hr := ht.map j
  have hl := map_mono j he
  rw [generated_map] at hr hl
  exact lower_closed ha hb ⟨_,hr,hl⟩

theorem exact_cost (u : List ℕ) :
    Dominates (generated k x) (generated k y) u ↔ n ≤ u.sum :=
  ⟨lower hi hy,upper hi hy u⟩

end Septic.Torus
