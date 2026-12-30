import Septic.PricePlaneIcosaMatrices
import Septic.PricePlaneCommon
import Septic.PricePlaneIdentities

/-! Записка 58. §§3–4. Проверка уравнения коники на трёх образующих. -/
namespace Septic.Price
open Module
namespace Plane
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t c : k}

namespace Icosa

set_option maxHeartbeats 1500000 in
theorem preserves [CharZero M] (ht : Root rel t) (j : Fin 3) :
    Preserves M 1 (0:k) (lin t (gens j)) := by
  fin_cases j
  · exact rotate_preserves t _ _
  · exact flip_conic t
  change Preserves M 1 (0:k) (lin t (gens 2))
  have hh : (algebraMap k M t)^2 = 1 + algebraMap k M t := by
    have hu := root_map M ht
    norm_num [Root,rel] at hu
    rw [hu]
    <;> ring
  intro u
  simp only [value,LinearMap.comp_apply,at_column]
  have H := conic_transform hh (u (e k 0)) (u (e k 1)) (u (e k 2))
  simp only [
    show gens 2 0 0 = (-1,0) from rfl,
    show gens 2 0 1 = (0,1) from rfl,
    show gens 2 0 2 = (-1,1) from rfl,
    show gens 2 1 0 = (0,1) from rfl,
    show gens 2 1 1 = (-1,1) from rfl,
    show gens 2 1 2 = (1,0) from rfl,
    show gens 2 2 0 = (-1,1) from rfl,
    show gens 2 2 1 = (1,0) from rfl,
    show gens 2 2 2 = (0,-1) from rfl]
  norm_num [read]
  refine Eq.trans ?_ (Eq.trans H ?_) <;> congr 1 <;> ring

end Icosa

end Plane

end Septic.Price
