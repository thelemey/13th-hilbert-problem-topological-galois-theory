import Septic.TorusAxes
import Septic.TorusBaseCost

/-! Записка 57. §§2,4. Необходимая делимость степени для общего уравнения над произвольным объемлющим полем. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
variable {W : Weight n}
variable [CharZero k] [CharZero Ω] [IsAlgClosed k]

open Descent

theorem Axes.closed (h : Axes k W r) [IsAlgClosed Ω] (ha : AlgebraicIndependent k x)
    (he : W.base k x ≤ E) (hd : 0 < extensionDegree (W.base k x) E)
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    2 ^ (r-u.sum) ∣ extensionDegree (W.base k x) E := by
  have ht : 0 < extensionDegree (W.base k x) F := by
    rw [← degree_mul he hr.le]
    exact Nat.mul_pos hd hr.degree
  obtain ⟨M,hl,hm,hg⟩ := finite_hull (he.trans hr.le) ht
  let X (i) : M := ⟨x i,hl (hf i)⟩
  have ha' : AlgebraicIndependent k X := AlgebraicIndependent.of_comp M.val ha
  have hh : restrict ((he.trans hr.le).trans hl) = W.base k X := by
    apply lift_injective M
    rw [lift_restrict]
    change W.base k x = (W.base k X).map M.val
    rw [W.base_map]
    rfl
  rw [← degree_within he (hr.le.trans hl)]
  refine h.normal ha' hh hm hg ?_ (hr.within hl)
    (fun i => (mem_restrict hl _).mpr (hf i))
  exact fun a h => (mem_restrict _ _).mpr (he ((mem_restrict _ _).mp h))

theorem Axes.degree (h : Axes k W r) (ha : AlgebraicIndependent k x)
    (he : W.base k x ≤ E) (hr : Route E F u) (hf : ∀ i, x i ∈ F) :
    2 ^ (r-u.sum) ∣ extensionDegree (W.base k x) E := by
  by_cases hd : extensionDegree (W.base k x) E = 0
  · rw [hd];exact dvd_zero _
  let M := AlgebraicClosure Ω
  let j := IsScalarTower.toAlgHom k Ω M
  have ha' := (j.algebraicIndependent_iff j.injective).mpr ha
  have hl := map_mono j he
  have hh := Monodromy.degree_map he j
  rw [W.base_map] at hl hh
  rw [← hh]
  exact h.closed ha' hl (by rw [hh];exact Nat.pos_of_ne_zero hd)
    (hr.map j) (fun i => ⟨_,hf i,rfl⟩)

theorem Axes.odd (h : Axes k W r) (ha : AlgebraicIndependent k x)
    (he : W.base k x ≤ E) (ho : Odd (extensionDegree (W.base k x) E))
    (hr : Route E F u) (hf : ∀ i, x i ∈ F) : r ≤ u.sum := by
  by_contra! h'
  have hh := (dvd_pow_self 2 (show r-u.sum ≠ 0 by omega)).trans (h.degree ha he hr hf)
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hh)

end Septic.Torus
