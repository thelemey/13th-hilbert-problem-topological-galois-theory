import Septic.HasseFieldAction

/-! Записка 55. §3. Перестановка меток и Фробениус на простых тензорах. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable {K : Type} [Field K]

theorem equal_on_generators {E D ι : Type} [AddCommGroup E] [AddCommGroup D] [Module k E]
    [Module K D] [Fintype ι] {f : k →+* K} (T S : E →ₛₗ[f] D)
    (u : ι → E) (c : ι → k) (h : ∀ i, T (u i) = S (u i)) :
    T (∑ i, c i • u i) = S (∑ i, c i • u i) := by
  simp only [map_sum,map_smulₛₗ,h]

variable [CharP k 17] [CharP K 17]

theorem permute_scalars (f : k →+* K) (g : Perm Label) (u : Exterior k four) :
    extendScalars f four (act k four g u) = act K four g (extendScalars f four u) := by
  let T : Exterior k four →ₛₗ[f] Exterior K four := (extendScalars f four).comp (act k four g)
  let S : Exterior k four →ₛₗ[f] Exterior K four := (act K four g).comp (extendScalars f four)
  have he (I : Parts four) : T (powerWedge (labels k) I) = S (powerWedge (labels k) I) := by
    simp only [T,S,LinearMap.comp_apply,powerWedge,act_wedge,extend_wedge]
    rfl
  change T u = S u
  rw [← expansion (labels_inj k) u]
  exact equal_on_generators (E:=Exterior k four) (D:=Exterior K four)
    (f:=f) (ι:=Parts four) T S _ _ he

theorem phi_scalars (f : k →+* K) (u : Exterior k four) :
    phi K four (extendScalars f four u) = extendScalars f four (phi k four u) := by
  apply (standardCoordinates K four).injective
  funext I
  change coefficient (labels K) I _ = coefficient (labels K) I _
  simp only [phi,standard_extension,frobenius_def,map_pow]

theorem fixed_constants {s : K →+* K} (f : k →+* K) (h : ∀ x, s (f x) = f x)
    (u : Exterior k four) :
    extendScalars s four (extendScalars f four u) = extendScalars f four u := by
  apply (standardCoordinates K four).injective
  funext I
  change coefficient (labels K) I _ = coefficient (labels K) I _
  simp only [standard_extension,h]


end Wedges

end Septic.HasseWitt
