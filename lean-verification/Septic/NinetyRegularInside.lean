import Septic.NinetyRegularAction

/-! Записка 52. Образ всего композита содержится в поле, порождённом предыдущей ступенью и одним новым элементом. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField TensorProduct
variable {B E M N Ω : Type} [Field B] [Field E] [Field M] [Field N] [Field Ω]
    [Algebra E Ω] [Algebra B N]
    [Algebra B M]
    [Algebra M Ω]
    {D : IntermediateField B M} [Algebra D N]

theorem generated_mem {A T U Ω : Type} [Field A] [Field T] [Field U] [Field Ω]
    [Algebra A T] [Algebra U Ω] (j : T →+* Ω) (W : IntermediateField U Ω)
    {S : Set T} (gen : adjoin A S = ⊤)
    (ha : ∀ a, j (algebraMap A T a) ∈ W) (hs : ∀ a ∈ S, j a ∈ W)
    (a : T) : j a ∈ W := by
  have hx : a ∈ adjoin A S := by rw [gen]; trivial
  refine adjoin_induction A (p:=fun y _ => j y ∈ W) hs ha ?_ ?_ ?_ hx
  · intro a b _ _ ha hb
    rw [map_add]
    exact W.add_mem ha hb
  · intro a _ ha
    rw [map_inv₀]
    exact W.inv_mem ha
  · intro a b _ _ ha hb
    rw [map_mul]
    exact W.mul_mem ha hb

theorem regular_inside {R : IntermediateField B N}
    (j : N →ₐ[D] Ω) (gen : adjoin R (Set.range (algebraMap D N)) = ⊤) {z : Ω}
    (hr : ∀ a : R, j a ∈ E⟮z⟯) (b : N) :
    j b ∈ adjoin E (insert z (Set.range (algebraMap M Ω))) := by
  let W := adjoin E (insert z (Set.range (algebraMap M Ω)))
  have hz : E⟮z⟯ ≤ W := adjoin_simple_le_iff.mpr (subset_adjoin E _ (Set.mem_insert _ _))
  apply generated_mem j.toRingHom W gen (fun a => hz (hr a)) _ b
  rintro _ ⟨a,rfl⟩
  change j (algebraMap D N a) ∈ W
  rw [j.commutes,IsScalarTower.algebraMap_apply D M Ω]
  exact subset_adjoin E _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))

end Septic.Ninety
