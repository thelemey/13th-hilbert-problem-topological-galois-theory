import Septic.HasseModes
import Mathlib.LinearAlgebra.Alternating.Basic

/-! Записка 55. §3. Для сравнения кососимметрических форм достаточно упорядоченных наборов показателей. -/
namespace Septic.HasseWitt
open Finset Polynomial
open scoped Classical
variable {four : Bool} {M : Type} [Field M]

abbrev PowerIndex := ↥(Icc 1 6 : Finset ℕ)
abbrev Positions (four : Bool) := Fin (exteriorSize four)

def pick (I : Parts four) (a : Positions four) : PowerIndex :=
  ⟨part I a,(mem_powersetCard.mp I.property).1 (I.val.orderEmbOfFin_mem _ a)⟩

theorem pick_injective (I : Parts four) : Function.Injective (pick I) :=
  fun _ _ he => (part I).injective (congrArg (fun y : PowerIndex => y.val) he)

theorem pick_mem (I : Parts four) (a : Positions four) : (pick I a).val ∈ I.val :=
  I.val.orderEmbOfFin_mem _ a

theorem pick_image (I : Parts four) : (univ.image (part I)) = I.val :=
  I.val.image_orderEmbOfFin_univ _

theorem pick_weight (I : Parts four) :
    (∑ i, (pick I i).val) = partWeight I := by
  change (∑ i, part I i) = ∑ i ∈ I.val, i
  exact (sum_image (f:=fun i => i) (s:=univ) (g:=⇑(part I))
    (part I).injective.injOn).symm.trans (by rw [pick_image])

theorem permuted_part (v : Positions four → PowerIndex) (hv : Function.Injective v) :
    ∃ (I : Parts four) (σ : Equiv.Perm (Positions four)), v = pick I ∘ σ := by
  let f := fun i => (v i).val
  have hi : Function.Injective f := Subtype.val_injective.comp hv
  let S := univ.image f
  have hc : S.card = exteriorSize four := by
    rw [show S = univ.image f from rfl,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hs : S ⊆ Icc 1 6 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (v i).property
  let I : Parts four := ⟨S,mem_powersetCard.mpr ⟨hs,hc⟩⟩
  let e := S.orderIsoOfFin hc
  let w : Positions four → S := fun i => ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hw : Function.Injective w := fun _ _ h => hi (congrArg (fun y : ↥S => y.val) h)
  let p := e.symm ∘ w
  have hp := e.symm.injective.comp hw
  refine ⟨I,Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),?_⟩
  funext i
  exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply (w i))).symm

noncomputable def standard (M : Type) [Field M] (I : Parts four)
    (a : Positions four) := Pi.basisFun M PowerIndex (pick I a)

theorem sorted_ext {A B : (PowerIndex → M) [⋀^Positions four]→ₗ[M] M}
    (h : ∀ I : Parts four, A (standard M I) = B (standard M I)) : A = B := by
  apply (Pi.basisFun M PowerIndex).ext_alternating
  intro v hv
  obtain ⟨I,σ,rfl⟩ := permuted_part v hv
  change A (standard M I ∘ σ) = B (standard M I ∘ σ)
  rw [A.map_perm,B.map_perm,h]

end Septic.HasseWitt
