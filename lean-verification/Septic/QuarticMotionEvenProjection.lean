import Septic.QuarticMotionBigMap

/-! Записка 62. §6. Десцент с орбиты симметрической группы на исходную точку при действии A₇. -/
namespace Septic.QuarticMotion
open Equiv
open scoped Classical
variable {M I J : Type} [Field M] {u v w : I → M}
variable {k : Type} [Field k] [Algebra k M] {D E : Derivation k M M}
variable {π : (Label → M) →ₗ[M] (Label → M)} {y : Label → M}

variable [CharZero M]

theorem even_projection (hr : Realizes k y)
    (hp : ∀ (φ : M ≃ₐ[k] M) z, π (φ ∘ z) = φ ∘ π z)
    {g : Perm Label} (hg : g ∈ A7) (h : Big k (π (y ∘ g))) :
    Big k (π y) := by
  obtain ⟨φ,hφ⟩ := hr ⟨g,hg⟩
  have he : y ∘ g = φ ∘ y := funext fun i => (hφ i).symm
  rw [he,hp] at h
  exact Big.of_map φ.toAlgHom h

theorem swap_projection (hr : Realizes k y)
    (hp : ∀ (φ : M ≃ₐ[k] M) z, π (φ ∘ z) = φ ∘ π z)
    {i j : Label} (hij : i ≠ j) (hs : ∀ z, π (z ∘ swap i j) = π z ∘ swap i j)
    {g : Perm Label} (h : Big k (π (y ∘ g))) : Big k (π y) := by
  rcases Int.units_eq_one_or g.sign with hg|hg
  · exact even_projection hr hp (Perm.mem_alternatingGroup.mpr hg) h
  have he : g * swap i j ∈ A7 := Perm.mem_alternatingGroup.mpr (by
    rw [map_mul,hg,Perm.sign_swap hij,neg_mul_neg,one_mul])
  apply even_projection hr hp he
  change Big k (π ((y ∘ g) ∘ swap i j))
  rw [hs]
  exact h.reindex _

end Septic.QuarticMotion
