import Septic.PricePlaneColumns

/-! Записка 58. §§3–4. Повороты и выбор корня над полем констант. -/
namespace Septic.Price
open Module
namespace Plane
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t c : k}

theorem root_exists [CharZero k] [IsAlgClosed k] (δ : Pair) : ∃ t : k, Root δ t := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((δ.2:k)^2 + 4*(δ.1:k)) (by decide : 0 < 2)
  refine ⟨((δ.2:k)+s)/2,?_⟩
  unfold Root
  linear_combination hs / 4

theorem root_map (M : Type) [Field M] [Algebra k M] {δ : Pair} (ht : Root δ t) :
    Root δ (algebraMap k M t) := by
  unfold Root at *
  rw [← map_pow,ht,map_add,map_mul,map_intCast,map_intCast]

variable [CharZero M]

theorem rotate_preserves (t : k) (r : ℕ) (c : k) : Preserves M r c (lin t rotation) := by
  intro u
  simp only [value,LinearMap.comp_apply,at_column]
  simp only [
    show rotation 0 0 = (0,0) from rfl,
    show rotation 0 1 = (0,0) from rfl,
    show rotation 0 2 = (2,0) from rfl,
    show rotation 1 0 = (2,0) from rfl,
    show rotation 1 1 = (0,0) from rfl,
    show rotation 1 2 = (0,0) from rfl,
    show rotation 2 0 = (0,0) from rfl,
    show rotation 2 1 = (2,0) from rfl,
    show rotation 2 2 = (0,0) from rfl]
  norm_num [read,form]
  ring

theorem flip_conic (t : k) : Preserves M 1 (0:k) (lin t halfTurn) := by
  intro u
  simp only [value,LinearMap.comp_apply,at_column]
  simp only [
    show halfTurn 0 0 = (2,0) from rfl,
    show halfTurn 0 1 = (0,0) from rfl,
    show halfTurn 0 2 = (0,0) from rfl,
    show halfTurn 1 0 = (0,0) from rfl,
    show halfTurn 1 1 = (-2,0) from rfl,
    show halfTurn 1 2 = (0,0) from rfl,
    show halfTurn 2 0 = (0,0) from rfl,
    show halfTurn 2 1 = (0,0) from rfl,
    show halfTurn 2 2 = (-2,0) from rfl]
  norm_num [read,form]
  <;> ring

theorem flip_quartic (t c : k) : Preserves M 2 c (lin t halfTurn) := by
  intro u
  simp only [value,LinearMap.comp_apply,at_column]
  simp only [
    show halfTurn 0 0 = (2,0) from rfl,
    show halfTurn 0 1 = (0,0) from rfl,
    show halfTurn 0 2 = (0,0) from rfl,
    show halfTurn 1 0 = (0,0) from rfl,
    show halfTurn 1 1 = (-2,0) from rfl,
    show halfTurn 1 2 = (0,0) from rfl,
    show halfTurn 2 0 = (0,0) from rfl,
    show halfTurn 2 1 = (0,0) from rfl,
    show halfTurn 2 2 = (-2,0) from rfl]
  norm_num [read,form]
  <;> ring

end Plane

end Septic.Price
