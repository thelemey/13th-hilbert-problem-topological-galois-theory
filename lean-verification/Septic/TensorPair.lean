import Septic.RegularFractions

/-! Записка 44, §9. Универсальное свойство тензорного произведения
для двух кольцевых отображений, совпадающих на поле скаляров. -/
namespace Septic
open IntermediateField
open scoped TensorProduct
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R]

theorem tensor_pair_ring (u v : E →+* R)
    (h : ∀ a : F, u (algebraMap F E a) = v (algebraMap F E a)) :
    ∃ j : E ⊗[F] E →+* R, ∀ x y, j (x ⊗ₜ[F] y) = u x * v y := by
  letI : Algebra F R := (u.comp (algebraMap F E)).toAlgebra
  let l : E →ₐ[F] R := { u with commutes' := fun _ => rfl }
  let r : E →ₐ[F] R := { v with commutes' := fun a => (h a).symm }
  exact ⟨(Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom,fun _ _ => rfl⟩

theorem scalar_tensors (F E : Type) [Field F] [Field E] [Algebra F E] (a : F) :
    (algebraMap F E a ⊗ₜ[F] (1 : E)) = ((1 : E) ⊗ₜ[F] algebraMap F E a) := by
  have he := TensorProduct.smul_tmul (R := F) a (1 : E) (1 : E)
  simpa only [Algebra.smul_def,mul_one] using he

theorem tensor_eq_on_adjoin {K : Type} [Field K] (u v : E →+* K)
    (h : ∀ a : F, u (algebraMap F E a) = v (algebraMap F E a))
    {s : Set E} (hs : ∀ a ∈ s, u a = v a) (a : adjoin F s) :
    u a = v a := by
  refine adjoin_induction F (p := fun y _ => u y = v y) hs h ?_ ?_ ?_ a.property
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx,hy]
  · intro x _ hx
    rw [map_inv₀,map_inv₀,hx]
  · intro x y _ _ hx hy
    rw [map_mul,map_mul,hx,hy]

theorem rational_fractions {A : Type} [CommRing A] {j : A →+* R}
    (u : E →+* R) {s : Set E}
    (h : ∀ a : F, RegularFraction j (u (algebraMap F E a)))
    (hs : ∀ x ∈ s, RegularFraction j (u x)) (ht : adjoin F s = ⊤) (x : E) :
    RegularFraction j (u x) := by
  have hm : x ∈ adjoin F s := by rw [ht]; trivial
  refine adjoin_induction F (p := fun y _ => RegularFraction j (u y)) hs h ?_ ?_ ?_ hm
  · intro x y _ _ hx hy
    rw [map_add]
    exact hx.add hy
  · intro x _ hx
    by_cases hz : x = 0
    · simpa only [hz,inv_zero] using hx
    · exact hx.invert (by rw [← map_mul,mul_inv_cancel₀ hz,map_one])
  · intro x y _ _ hx hy
    rw [map_mul]
    exact hx.mul hy

end Septic
