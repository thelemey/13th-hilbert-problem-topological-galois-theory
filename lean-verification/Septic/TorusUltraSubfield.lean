import Septic.TorusUltraField
import Septic.TorusClosed

/-! Записка 57. §5. Поле семейств, принадлежащих заданным подполям почти всюду по ультрафильтру. -/
namespace Septic.Torus
open Filter Polynomial IntermediateField
open scoped Classical IntermediateField
variable {I M : Type} [Field M] (U : Ultrafilter I)
variable {k : Type} [Field k] [Algebra k M]

namespace Ultra

def diagonal : M →+* Ultra U M := (germHom U).comp (Pi.ringHom (fun _ : I => RingHom.id M))

scoped instance (k : Type) [Field k] [Algebra k M] : Algebra k (Ultra U M) where
  smul c x := c • x
  algebraMap := (diagonal U).comp (algebraMap k M)
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    obtain ⟨f,rfl⟩ := representative U x
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => Algebra.smul_def c (f i))

def embed : M →ₐ[k] Ultra U M where
  __ := diagonal U
  commutes' _ := rfl

def product (A : I → IntermediateField k M) : IntermediateField k (Ultra U M) where
  carrier := {x | ∃ f : I → M, germHom U f = x ∧ ∀ᶠ i in (U : Filter I), f i ∈ A i}
  add_mem' := by
    rintro a b ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add _ _ _,(hf.and hg).mono fun _ h => add_mem h.1 h.2⟩
  mul_mem' := by
    rintro a b ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,map_mul _ _ _,(hf.and hg).mono fun _ h => mul_mem h.1 h.2⟩
  inv_mem' := by
    rintro a ⟨f,rfl,hf⟩
    exact ⟨f⁻¹,rfl,hf.mono fun _ h => inv_mem h⟩
  algebraMap_mem' := fun a => ⟨fun _ => algebraMap k M a,rfl,
    Eventually.of_forall fun i => (A i).algebraMap_mem a⟩

theorem mem_product {A : I → IntermediateField k M} {f : I → M} :
    germHom U f ∈ product U A ↔ ∀ᶠ i in (U : Filter I), f i ∈ A i := by
  constructor
  · rintro ⟨g,hg,h⟩
    have hh : g =ᶠ[(U : Filter I)] f := Germ.coe_eq.mp hg
    exact (h.and hh).mono fun i hi => hi.2 ▸ hi.1
  exact fun h => ⟨_,rfl,h⟩

def power (A : IntermediateField k M) : IntermediateField k (Ultra U M) :=
  product U (fun _ => A)

theorem mem_power (A : IntermediateField k M) (x : M) :
    embed (k:=k) U x ∈ power U A ↔ x ∈ A :=
  (mem_product U (A:=fun _ => A) (f:=fun _ => x)).trans eventually_const

end Ultra

end Septic.Torus
