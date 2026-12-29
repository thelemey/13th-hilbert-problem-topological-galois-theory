import Septic.HasseBranchInvariantMatrix
import Septic.HasseBranchChangeBasis

/-! Записка 55. §4. Единственное разложение инвариантов по клиньям степенных столбцов в точке ветвления. -/
namespace Septic.HasseWitt
open Finset Frobenius PowerSeries
open scoped Classical PowerSeries
variable {k : Type} [Field k]

namespace Branch
open Matrix
variable {x : Label → k⟦X⟧}
set_option maxRecDepth 3000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {r : ℕ}

noncomputable def generator (x : Label → k⟦X⟧) (I : Subsets (Fin 6) r) : Ext k⟦X⟧ (Fin 6) r :=
  exteriorPower.ιMulti k⟦X⟧ r (fun i j => reduced x j (select I i))

noncomputable def combination (x : Label → k⟦X⟧) (c : Subsets (Fin 6) r → k⟦X⟧) :=
  ∑ I, ram k (c I) • generator x I

variable {e : (Subsets (Fin 6) r → k⟦X⟧) ≃ₗ[k⟦X⟧] Ext k⟦X⟧ (Fin 6) r}

theorem Descends.image {A : Matrix (Fin 6) (Fin 6) k⟦X⟧} (h : Descends x A)
    (he : ∀ I, e (Pi.basisFun k⟦X⟧ _ I) = exteriorPower.ιMulti k⟦X⟧ r
      (fun i j => A j (select I i))) (I : Subsets (Fin 6) r) :
    liftExt (0:Fin 6) k r (e (Pi.basisFun k⟦X⟧ _ I)) = generator x I := by
  rw [he,lift_pure,generator]
  congr 1
  funext i
  exact h (select I i)

theorem Descends.combination {A : Matrix (Fin 6) (Fin 6) k⟦X⟧} (h : Descends x A)
    (he : ∀ I, e (Pi.basisFun k⟦X⟧ _ I) = exteriorPower.ιMulti k⟦X⟧ r
      (fun i j => A j (select I i))) (c : Subsets (Fin 6) r → k⟦X⟧) :
    liftExt (0:Fin 6) k r (e c) = combination x c := by
  have hc : c = ∑ I, c I • Pi.basisFun k⟦X⟧ _ I := by
    funext J
    rw [Finset.sum_apply,sum_eq_single J]
    · simp
    · intro I _ hI
      simp [Ne.symm hI]
    simp
  conv_lhs => rw [hc,map_sum,map_sum]
  apply sum_congr rfl
  intro I _
  rw [LinearEquiv.map_smul,LinearMap.map_smulₛₗ,h.image he]
  rfl

variable [CharP k 17]

theorem Simple.local_basis (h : Simple x) (y : Ext k⟦X⟧ (Fin 6) r) :
    deckExt (0:Fin 6) k r y = y ↔ ∃! c, combination x c = y := by
  obtain ⟨A,hA,_⟩ := h.matrix
  obtain ⟨e,he⟩ := wedge_basis_exists (A:=A) (h.matrix_unit hA) r
  rw [invariant_criterion]
  constructor
  · rintro ⟨w,rfl,_⟩
    refine ⟨e.symm w,?_,fun c hc => ?_⟩
    · dsimp only
      rw [← hA.combination he,LinearEquiv.apply_symm_apply]
    dsimp only at hc
    rw [← hA.combination he] at hc
    exact e.eq_symm_apply.mpr (lift_ext_inj _ hc)
  rintro ⟨c,rfl,_⟩
  rw [← hA.combination he]
  exact ⟨_,rfl,fun _ hh => lift_ext_inj _ hh⟩


end Branch

end Septic.HasseWitt
