import Septic.TorusDivisibility
import Septic.TorusLower
import Septic.MonodromyPrice

/-! Записка 57. §3. Делимость степени над произвольным полем без нормальности вспомогательного расширения. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable [IsAlgClosed k] [CharZero k] [CharZero Ω] {u : List ℕ}
variable {E F : IntermediateField k Ω}

open Descent

omit [IsAlgClosed k] [CharZero k] [CharZero Ω] in
theorem degree_within {K M : IntermediateField k Ω} (h : K ≤ E) (he : E ≤ M) :
    extensionDegree (restrict (h.trans he)) (restrict he) = extensionDegree K E := by
  have hh : restrict (h.trans he) ≤ restrict he :=
    fun a ha => (mem_restrict he _).mpr (h ((mem_restrict _ _).mp ha))
  have hd := (Monodromy.degree_map hh M.val).symm
  change _ = extensionDegree (lift (restrict (h.trans he))) (lift (restrict he)) at hd
  rwa [lift_restrict,lift_restrict] at hd

include hi hy

theorem degree_closed [IsAlgClosed Ω] (he : generated k x ≤ E)
    (hd : 0 < extensionDegree (generated k x) E) (hr : Route E F u) (hf : ∀ i, y i ∈ F) :
    2 ^ (n-u.sum) ∣ extensionDegree (generated k x) E := by
  have ht : 0 < extensionDegree (generated k x) F := by
    rw [← degree_mul he hr.le]
    exact Nat.mul_pos hd hr.degree
  obtain ⟨M,hl,hm,hg⟩ := finite_hull (he.trans hr.le) ht
  let X (i) : M := ⟨x i,hl (hr.le (he (inside k x i).property))⟩
  let Y (i) : M := ⟨y i,hl (hf i)⟩
  have ha : AlgebraicIndependent k X := AlgebraicIndependent.of_comp M.val hi
  have hb (i) : Y i ^ 2 = X i := Subtype.ext (hy i)
  have hh : restrict ((he.trans hr.le).trans hl) = generated k X := generated_within x _
  rw [← degree_within he (hr.le.trans hl)]
  refine divisibility_identified ha hb hh hm hg ?_ (hr.within hl)
    (fun i => (mem_restrict hl _).mpr (hf i))
  exact fun a h => (mem_restrict _ _).mpr (he ((mem_restrict _ _).mp h))

theorem base_degree (he : generated k x ≤ E) (hr : Route E F u) (hf : ∀ i, y i ∈ F) :
    2 ^ (n-u.sum) ∣ extensionDegree (generated k x) E := by
  by_cases hd : extensionDegree (generated k x) E = 0
  · rw [hd];exact dvd_zero _
  let M := AlgebraicClosure Ω
  let j := IsScalarTower.toAlgHom k Ω M
  have ha := (j.algebraicIndependent_iff j.injective).mpr hi
  have hb (i) : (j ∘ y) i ^ 2 = (j ∘ x) i := by
    simp only [Function.comp_apply,← map_pow,hy]
  have hl := map_mono j he
  have hh := Monodromy.degree_map he j
  rw [generated_map] at hl hh
  rw [← hh]
  exact degree_closed ha hb hl (by rw [hh];exact Nat.pos_of_ne_zero hd)
    (hr.map j) (fun i => ⟨_,hf i,rfl⟩)

end Septic.Torus
