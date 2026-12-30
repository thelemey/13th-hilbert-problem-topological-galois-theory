import Septic.QuarticMotionMarkedOrbit
import Septic.QuarticMotionFree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Записка 62. §6. Выделение свободной тройки в линейном образе ранга три. -/
namespace Septic.QuarticMotion
open Equiv Finset
open scoped Classical
variable {M : Type} [Field M] {s t : Fin 4 ↪ Label} {y : Label → M}
variable {f : (Label → M) →ₗ[M] (Fin 3 → M)} {u v w : Label → M}

variable {π : (Label → M) →ₗ[M] (Label → M)} [CharZero M]

theorem marked_range (hu : Marked t u 1) (hv : Marked t v 2) (hw : Marked t w 3)
    (hp : π 1 = 0) (hr : Module.finrank M (LinearMap.range π) = 3) :
    ∃ σ : Perm Label, Free (π (u ∘ σ)) (π (v ∘ σ)) (π (w ∘ σ)) := by
  let e := LinearEquiv.ofFinrankEq (R:=M) (LinearMap.range π) (Fin 3 → M)
    (by rw [hr,Module.finrank_pi,Fintype.card_fin])
  let f := e.toLinearMap.comp π.rangeRestrict
  have hf : f 1 = 0 := (congrArg e (show π.rangeRestrict 1 = 0 by
    exact Subtype.ext hp)).trans (map_zero e)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨⟨_,x,rfl⟩,rfl⟩ := e.surjective z
    exact ⟨x,rfl⟩
  obtain ⟨σ,hσ⟩ := marked_orbit hu hv hw hf hs
  refine ⟨σ,?_⟩
  intro a b c he
  have hh : a • π (u ∘ σ) + b • π (v ∘ σ) + c • π (w ∘ σ) = 0 := funext he
  have ht : a • π.rangeRestrict (u ∘ σ) + b • π.rangeRestrict (v ∘ σ) +
      c • π.rangeRestrict (w ∘ σ) = 0 := Subtype.ext hh
  have hm := congrArg e ht
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at hm
  exact free_of_vol hσ a b c (congrFun hm)

end Septic.QuarticMotion
