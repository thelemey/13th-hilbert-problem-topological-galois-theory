import Septic.FixedSquare
import Septic.AmbientSign
import Mathlib.RingTheory.Norm.Transitivity

/-! Записка 48, §6. Норма равна произведению семи координат.
Если нормированный квадрат имеет корень в поле разложения,
то имеет его и в поле метки. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

theorem slot_norm {E A Ω : Type} [Field E] [Field A] [Field Ω]
    [Algebra E A] [Algebra E Ω] [FiniteDimensional E A] [Algebra.IsSeparable E A]
    [IsAlgClosed Ω] (σ : Label ↪ (A →ₐ[E] Ω)) (hd : finrank E A = 7) (z : A) :
    algebraMap E Ω (Algebra.norm E z) = ∏ i, slots σ z i := by
  have hb := (Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨σ.injective,by rw [AlgHom.card,hd,Fintype.card_fin]⟩
  rw [Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_equiv (Equiv.ofBijective σ hb) (slots σ z)
    (fun τ : A →ₐ[E] Ω => τ z) (fun _ => rfl)).symm

variable {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x)
    (hi : Function.Injective x) (σ : Label ↪ (E⟮x 0⟯ →ₐ[E] M))
    (hσ : slots σ (rootAt E (x 0)) = x)

omit [IsGalois E M] in
include hσ in
theorem slot_zero : σ 0 = E⟮x 0⟯.val := by
  apply adjoin_algHom_ext E
  rintro a (rfl : a = x 0)
  exact congrFun hσ 0

include hx hi hσ in
theorem slot_square_descent (z : E⟮x 0⟯) {v : M}
    (hv : v^2 = slots σ z 0) :
    ∃ h : E⟮x 0⟯, h^2 = z := by
  have he (g : A7) (hg : g • (0 : Label) = 0) : π g (v^2) = v^2 := by
    rw [hv,slots_permute π hx σ hσ,hg]
  have hm := fixed_square_member π hx hi he
  refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
  rw [slots,slot_zero σ hσ] at hv
  exact hv

end Septic
