import Septic.CurveIndexSliceModel
import Septic.CurveIndexSliceSwap

/-! Записка 04. §4. На прямой u = 1 поле всех семи меток имеет степень 5040. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : SliceModel k j s z)
include m

theorem SliceModel.galois :
    ∃ ρ : Perm Label ≃* (M ≃ₐ[k⟮s⟯] M), ∀ g i, ρ g (z i) = z (g i) := by
  obtain ⟨h,hg,_⟩ := m.fields
  letI := hg
  have hgen : adjoin k⟮s⟯ (Set.range z) = ⊤ := Ninety.generated m.gen
  have he := slice_symmetric m.shape h m.trans m.roots m.inj hgen
  have hr (g : Perm Label) : ∃ σ : M ≃ₐ[k⟮s⟯] M, ∀ i, σ (z i) = z (g i) :=
    Ninety.member.mp (show g ∈ Ninety.group k s z by rw [he];trivial)
  choose σ hσ using hr
  let φ : Perm Label →* (M ≃ₐ[k⟮s⟯] M) := {
    toFun := σ
    map_one' := label_ext hgen (fun i => hσ 1 i)
    map_mul' := fun g u => label_ext hgen fun i => by
      change σ (g*u) (z i) = σ g (σ u (z i))
      rw [hσ,hσ,hσ,Perm.mul_apply] }
  have hin : Function.Injective φ := by
    intro g u hu
    apply Equiv.ext
    intro i
    exact m.inj ((hσ g i).symm.trans ((DFunLike.congr_fun
      (show σ g = σ u from hu) (z i)).trans (hσ u i)))
  have hon : Function.Surjective φ := by
    intro τ
    obtain ⟨p,_,ht⟩ := slice_permute m.roots m.inj τ
    exact ⟨p,label_ext hgen fun i => (hσ p i).trans (ht i).symm⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hin,hon⟩,hσ⟩

theorem SliceModel.degree : finrank k⟮s⟯ M = 5040 := by
  obtain ⟨_,hg,hf⟩ := m.fields
  letI := hg
  letI := hf
  obtain ⟨ρ,_⟩ := m.galois
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr ρ.toEquiv,Nat.card_perm,Nat.card_fin]
  decide

end Septic.CurveIndex
