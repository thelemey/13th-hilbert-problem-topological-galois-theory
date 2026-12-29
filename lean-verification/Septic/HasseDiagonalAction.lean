import Septic.HasseFieldChange

/-! Записка 55. §3. Полулинейное диагональное действие и его матрица в базисе степенных клиньев. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable [CharP k 17] {z : Label → k}

omit [CharP k 17] in
theorem semilinear_sum {E D ι : Type} [AddCommGroup E] [AddCommGroup D] [Module k E]
    [Module k D] [Fintype ι] {f : k →+* k} (T : E →ₛₗ[f] D)
    (u : ι → E) (c : ι → k) :
    T (∑ i, c i • u i) = ∑ i, f (c i) • T (u i) := by
  simp only [map_sum,map_smulₛₗ]

theorem coefficient_rule (hz : Function.Injective z) {f : k →+* k}
    (T : Exterior k four →ₛₗ[f] Exterior k four) (x : Exterior k four) (I : Parts four) :
    coefficient z I (T x) = ∑ J, f (coefficient z J x) *
      coefficient z I (T (powerWedge z J)) := by
  conv_lhs => rw [← expansion hz x]
  rw [semilinear_sum (E:=Exterior k four) (D:=Exterior k four) (ι:=Parts four) (f:=f)
        T (powerWedge z) (fun J => coefficient z J x),
    apply_combination (E:=Exterior k four) (ι:=Parts four) (k:=k)
        (coefficient z I) (fun J => T (powerWedge z J)) (fun J => f (coefficient z J x))]

noncomputable def diagonal (f : k →+* k) (g : Perm Label) (four : Bool) :
    Exterior k four →ₛₗ[f] Exterior k four :=
  (act k four g).comp (extendScalars f four)

theorem act_wedge (g : Perm Label) (v : Positions four → Label → k) :
    act k four g (wedge v) = wedge (fun a => v a ∘ g.symm) := by
  rw [act,wedge,exteriorPower.map_apply_ιMulti,wedge]
  simp only [Function.comp_def,permute_center]

theorem diagonal_wedge (f : k →+* k) (g : Perm Label) (v : Positions four → Label → k) :
    diagonal f g four (wedge v) = wedge (fun a => f ∘ v a ∘ g.symm) := by
  rw [diagonal,LinearMap.comp_apply,extend_wedge,act_wedge]
  rfl

theorem fixed_wedge {f : k →+* k} {g : Perm Label} (hp : ∀ i, f (z i) = z (g i))
    (I : Parts four) : diagonal f g four (powerWedge z I) = powerWedge z I := by
  rw [powerWedge,diagonal_wedge]
  congr 1
  funext a i
  simp [columns,hp]

theorem diagonal_coeff {f : k →+* k} {g : Perm Label} (hz : Function.Injective z)
    (hp : ∀ i, f (z i) = z (g i)) (x : Exterior k four) (I : Parts four) :
    coefficient z I (diagonal f g four x) = f (coefficient z I x) := by
  rw [coefficient_rule hz]
  simp [fixed_wedge hp,on_section hz]


end Wedges

end Septic.HasseWitt
