import Septic.NinetyReplacement
import Septic.NinetyUniform

/-! Записка 52. Зависимость в конечном слое уменьшила бы сумму скручиваний. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)

omit [DecidableEq ι] [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem supported_combination (c : ι → k)
    (hb : ∀ j, c j ≠ 0 → BoundedAt w n (A.col j)) :
    BoundedAt w n (A *ᵥ liftVec M c) := by
  intro i
  apply AtLeast.sum
  intro j _
  change AtLeast w n (A i j * algebraMap k M (c j))
  by_cases h : c j = 0
  · rw [h,map_zero,mul_zero]
    exact AtLeast.zero _ _
  rw [mul_comm]
  exact (hb j h i).mul_const _

include m₀

theorem Minimal.at_finite (F : Minimal B V d A) (hu : Uniform V) (hw : Value w s a) :
    Saturated w (-B.coeff w.val) (Nat.card (inertia k⟮s⟯ w) : ℤ) A := by
  intro c hc
  by_contra hn
  obtain ⟨j,hj,hmax⟩ := highest hn d
  let t := algebraMap k M a - s
  have ht : t ≠ 0 := fun he => shift_transcendental m₀.trans a (by change IsAlgebraic k t;rw [he];exact isAlgebraic_zero)
  have ht' : t ∈ k⟮s⟯ := k⟮s⟯.sub_mem (k⟮s⟯.algebraMap_mem _) (mem_adjoin_simple_self _ _)
  let y := A *ᵥ liftVec M c
  have hy : y ∈ V := column_sum F.1.member _
  apply F.no_replace (j:=j) (c:=t⁻¹ • liftVec M c)
  · intro i
    exact k⟮s⟯.mul_mem (k⟮s⟯.inv_mem ht') (k⟮s⟯.algebraMap_mem _)
  · exact mul_ne_zero (inv_ne_zero ht) ((_root_.map_ne_zero _).mpr hj)
  rw [mulVec_smul]
  constructor
  · intro p hp i
    have hh := AtLeast.exact_order p t⁻¹
    rw [inv_order] at hh
    by_cases ha : Value p s a
    · haveI := m₀.properties.2.1
      have hv := (hu.finite m₀ hy hw hc ha i)
      have hd : placeOrder p.val t = (Nat.card (inertia k⟮s⟯ w) : ℤ) := by
        rw [← finite_index m₀.properties.1 m₀.trans hw,m₀.order_finite hw]
        exact m₀.order_finite ha
      rw [hd] at hh
      exact (hh.mul hv).weaken (by omega)
    have hv := bounded_combination (fun r => (F.1.bounds r).1 p hp) c i
    rw [show placeOrder p.val t = 0 from outside_fiber hp ha] at hh
    exact (hh.mul hv).weaken (by omega)
  intro p hp i
  have hh := AtLeast.exact_order p t⁻¹
  rw [inv_order,show placeOrder p.val t = -7 from
    (linear_pole hp a).trans (m₀.order_seven hp)] at hh
  have hv : BoundedAt p (5-7*d j) y := by
    refine supported_combination c fun r hr i => ?_
    have := hmax r hr
    exact ((F.1.bounds r).2 p hp i).weaken (by omega)
  exact (hh.mul (hv i)).weaken (by omega)

end Septic.Ninety
