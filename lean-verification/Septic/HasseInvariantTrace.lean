import Septic.HasseTwist

/-! Записка 55. §5. След ограничения на неподвижное подпространство произвольной инволюции. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable {E : Type} [AddCommGroup E] [Module k E]

def fixedSpace (s : E →ₗ[k] E) := LinearMap.ker (s - LinearMap.id)

theorem fixed_iff (s : E →ₗ[k] E) (x : E) : x ∈ fixedSpace s ↔ s x = x := by
  rw [fixedSpace,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

variable {f s : E →ₗ[k] E} [CharP k 17]

def induced (h : ∀ x, s (f x) = f (s x)) : fixedSpace s →ₗ[k] fixedSpace s :=
  f.restrict (fun x hx => (fixed_iff s _).mpr ((h x).trans
    (congrArg f ((fixed_iff s x).mp hx))))

noncomputable def projectFixed (hs : ∀ x, s (s x) = x) : E →ₗ[k] fixedSpace s :=
  (((2:k)⁻¹) • (LinearMap.id + s)).codRestrict (fixedSpace s) (by
    intro x
    rw [fixed_iff,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
      map_smul,map_add,hs,add_comm])

theorem projectFixed_fix (hs : ∀ x, s (s x) = x) (x : fixedSpace s) :
    projectFixed hs x.val = x := by
  apply Subtype.ext
  change (2:k)⁻¹ • (x.val + s x.val) = x.val
  rw [(fixed_iff s x.val).mp x.property,← two_smul k,inv_smul_smul₀ (two_ne k)]

theorem fixed_trace [FiniteDimensional k E] (hs : ∀ x, s (s x) = x)
    (h : ∀ x, s (f x) = f (s x)) :
    LinearMap.trace k _ (induced h) =
      (LinearMap.trace k E f + LinearMap.trace k E (s.comp f)) / 2 := by
  let p := projectFixed hs
  let i := (fixedSpace s).subtype
  have he : induced h = p.comp (f.comp i) := by
    apply LinearMap.ext
    intro x
    exact (projectFixed_fix hs (induced h x)).symm
  have hh : (f.comp i).comp p = (2:k)⁻¹ • (f + s.comp f) := by
    apply LinearMap.ext
    intro x
    change f ((2:k)⁻¹ • (x + s x)) = (2:k)⁻¹ • (f x + s (f x))
    rw [map_smul,map_add,h]
  rw [he,LinearMap.trace_comp_comm',hh,map_smul,map_add,smul_eq_mul,div_eq_mul_inv,mul_comm]


end Wedges

end Septic.HasseWitt
