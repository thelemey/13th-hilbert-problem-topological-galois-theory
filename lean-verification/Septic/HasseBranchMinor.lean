import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Determinant

/-! Записка 55. §4. Координаты внешней степени свободного модуля над произвольным коммутативным кольцом. -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

namespace Branch

abbrev Subsets (ι : Type) [LinearOrder ι] [Fintype ι] (r : ℕ) :=
  ↥((univ : Finset ι).powersetCard r)

def select (I : Subsets ι r) : Fin r ↪o ι :=
  I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2

theorem select_image (I : Subsets ι r) : univ.image (select I) = I.val :=
  I.val.image_orderEmbOfFin_univ _

theorem select_inj : Function.Injective (select (ι:=ι) (r:=r)) := by
  intro I J he
  exact Subtype.ext (by rw [← select_image I,← select_image J,he])

theorem sorted (v : Fin r → ι) (hv : Function.Injective v) :
    ∃ (I : Subsets ι r) (σ : Equiv.Perm (Fin r)), v = select I ∘ σ := by
  let S := univ.image v
  have hc : S.card = r := by
    rw [show S = univ.image v from rfl,card_image_of_injective _ hv,card_univ,Fintype.card_fin]
  let I : Subsets ι r := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
  let e := S.orderIsoOfFin hc
  let w : Fin r → S := fun i => ⟨v i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hw : Function.Injective w := fun _ _ h => hv (congrArg (fun y : ↥S => y.val) h)
  let p := e.symm ∘ w
  have hp := e.symm.injective.comp hw
  refine ⟨I,Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),?_⟩
  funext i
  exact (congrArg Subtype.val (e.apply_symm_apply (w i))).symm

abbrev Ext (R : Type) [CommRing R] (ι : Type) (r : ℕ) := ↥(⋀[R]^r (ι → R))

noncomputable def standardWedge (R : Type) [CommRing R] (I : Subsets ι r) : Ext R ι r :=
  exteriorPower.ιMulti R r (Pi.basisFun R ι ∘ select I)

noncomputable def minor (R : Type) [CommRing R] (I : Subsets ι r) : Dual R (Ext R ι r) :=
  exteriorPower.pairingDual R (ι → R) r
    (exteriorPower.ιMulti R r ((fun i => (LinearMap.proj i : Dual R (ι → R))) ∘ select I))

theorem minor_apply (I : Subsets ι r) (v : Fin r → ι → R) :
    minor R I (exteriorPower.ιMulti R r v) = (Matrix.of fun a b => v b (select I a)).det := by
  rw [minor,exteriorPower.pairingDual_ιMulti_ιMulti]
  exact Matrix.det_transpose _

theorem minor_standard (R : Type) [CommRing R] (I J : Subsets ι r) :
    minor R I (standardWedge R J) = if I = J then 1 else 0 := by
  let d : ι → Dual R (ι → R) := fun i => LinearMap.proj i
  have he (i : ι) : d i (Pi.basisFun R ι i) = 1 := by simp [d]
  have hz : ∀ ⦃i j : ι⦄, i ≠ j → d i (Pi.basisFun R ι j) = 0 := by
    intro i j h
    simp [d,h]
  split
  · subst J
    exact exteriorPower.pairingDual_apply_apply_eq_one (Pi.basisFun R ι) d he hz r (select I)
  rename_i h
  exact exteriorPower.pairingDual_apply_apply_eq_one_zero (Pi.basisFun R ι) d hz r
    (select I) (select J) (select_inj.ne h)


end Branch

end Septic.HasseWitt
