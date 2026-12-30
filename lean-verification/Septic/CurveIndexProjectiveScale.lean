import Septic.CurveIndexArtinSum
import Mathlib.GroupTheory.Perm.Basic

/-! Записка 04. §4. От проективного перестановочного действия к линейному на координатах. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k D G : Type} [Field k] [Field D] [Algebra k D] [Group G]
    {τ : G →* (D ≃ₐ[k] D)} {c : G → D}
variable {ι : Type} {p : G →* Equiv.Perm ι} {x : ι → D}

def ProjectiveAction (τ : G →* (D ≃ₐ[k] D)) (p : G →* Equiv.Perm ι) (x : ι → D) :=
  ∀ g, ∃ a : D, a ≠ 0 ∧ ∀ i, τ g (x i) = a * x (p g i)

theorem ProjectiveAction.scale [Finite G] (hp : ProjectiveAction τ p x)
    (hi : Function.Injective τ) (hn : ∃ i, x i ≠ 0) :
    ∃ a : D, a ≠ 0 ∧ ∀ g i, τ g (a*x i) = a*x (p g i) := by
  choose b hb he using hp
  have hc (g h : G) : b (g*h) = b g * τ g (b h) := by
    obtain ⟨i,hi⟩ := hn
    obtain ⟨l,rfl⟩ := (p (g*h)).surjective i
    apply mul_right_cancel₀ hi
    rw [← he,map_mul]
    change τ g (τ h (x l)) = _
    rw [he,map_mul,he,map_mul,Equiv.Perm.mul_apply]
    rw [mul_assoc,mul_left_comm]
  obtain ⟨a,ha,hh⟩ := rational_trivialization hi (hb 1) hc
  refine ⟨a,ha,fun g i => ?_⟩
  rw [map_mul,he,← mul_assoc,hh]

theorem ProjectiveAction.all_ne (hp : ProjectiveAction τ p x)
    (hm : ∀ i l, ∃ g, p g i = l) (hn : ∃ i, x i ≠ 0) :
    ∀ i, x i ≠ 0 := by
  obtain ⟨l,hl⟩ := hn
  intro i hi
  obtain ⟨g,hg⟩ := hm l i
  obtain ⟨a,_,ha⟩ := hp g
  apply hl
  apply (τ g).injective
  rw [ha,hg,hi,mul_zero,map_zero]

end Septic.CurveIndex
