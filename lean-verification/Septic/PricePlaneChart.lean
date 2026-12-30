import Septic.PricePlaneForm
import Septic.TwoParameters
import Septic.PriceProfile

/-! Записка 58. §§3–4. Поле отношений имеет степень трансцендентности не более единицы. -/
namespace Septic.Price
open Cost Torus Descent Finset Module IntermediateField
open scoped Classical TensorProduct
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [Group G] {E L : IntermediateField k M} {π : (M ≃ₐ[E] M) → G}
    {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] M} {d : ℕ}
namespace Plane

open Polynomial
open scoped IntermediateField

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

theorem affine_chart {x y z a : M} {r : ℕ} (hx : x ≠ 0) (hh : form r a x y z = 0) :
    form r a 1 (y/x) (z/x) = 0 := by
  have he : form r a (x/x) (y/x) (z/x) = form r a x y z / (x^r*x^r) := by
    simp only [form,div_pow,div_mul_div_comm,← add_div]
    rw [← mul_div_assoc,← add_div]
  rwa [div_self hx,hh,zero_div] at he

theorem chart_field {y z : M} {r : ℕ} {c : k} (hr : 0 < r)
    (hh : form r (algebraMap k M c) 1 y z = 0) :
    ∃ L : IntermediateField k M, y ∈ L ∧ z ∈ L ∧ Algebra.trdeg k L ≤ 1 := by
  let F := k⟮y⟯
  let b : F := ⟨y,mem_adjoin_simple_self k y⟩
  let a := algebraMap k F c
  let q : F[X] := form r (C a) (C 1) (C b) X
  have ht : Top q (r+r) (form r a 0 0 1) :=
    form_top r a (by simp [Top,coeff_one]) (by simp [Top]) (by simp [Top])
  have hn : q ≠ 0 := by
    intro he
    have hc := ht.2
    simp [he,form,zero_pow hr.ne'] at hc
  have hz : aeval z q = 0 := by
    have ha : algebraMap F M a = algebraMap k M c := rfl
    have hb : algebraMap F M b = y := rfl
    simp only [q,form,map_add,map_mul,map_pow,aeval_C,aeval_X,map_one,ha,hb]
    exact hh
  have hi : IsIntegral F z := IsAlgebraic.isIntegral ⟨q,hn,hz⟩
  letI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨enlarge F z,le_enlarge F z b.property,mem_enlarge F z,?_⟩
  change Algebra.trdeg k F⟮z⟯ ≤ 1
  rw [trdeg_algebraic k F F⟮z⟯]
  have he := trdeg_generators k (fun _ : Unit => y)
  rw [Set.range_const,Cardinal.mk_fintype,Fintype.card_unit,Nat.cast_one] at he
  exact he

end Plane

end Septic.Price
