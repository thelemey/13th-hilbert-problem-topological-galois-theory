import Mathlib.FieldTheory.Galois.NormalBasis

/-! Записка 57. §5. Реализация любого действия конечной группы Галуа на метках различными элементами поля. -/
namespace Septic.Torus
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n : ℕ}

theorem normal_labels [CharZero k] [FiniteDimensional k M] [IsGalois k M]
    (π : (M ≃ₐ[k] M) →* Equiv.Perm (Fin n)) :
    ∃ x : Fin n → M, Function.Injective x ∧ ∀ g i, g (x i) = x (π g i) := by
  let G := M ≃ₐ[k] M
  let b := IsGalois.normalBasis k M
  let c (i : Fin n) (g : G) : k := ((π g⁻¹ i).val : k)
  let x (i : Fin n) : M := ∑ g : G, c i g • b g
  refine ⟨x,?_,?_⟩
  · have hh (i : Fin n) : b.repr (x i) 1 = (i.val:k) := by
      simp [x,map_sum,Module.Basis.repr_self,Finsupp.finset_sum_apply,Finsupp.single_apply,c]
    intro i j h
    apply Fin.ext
    apply Nat.cast_injective (R:=k)
    rw [← hh,← hh,h]
  intro g i
  have hb (h : G) : g (b h) = b (g*h) := by
    conv_lhs => rw [show b h = h (b 1) from IsGalois.normalBasis_apply h]
    exact (IsGalois.normalBasis_apply (g*h)).symm
  unfold x
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  have hc : c (π g i) (g*h) = c i h := by
    simp [c,mul_inv_rev]
  rw [map_smul,hb,Equiv.coe_mulLeft,hc]

end Septic.Torus
