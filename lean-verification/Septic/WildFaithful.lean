import Septic.WildStabilizer
import Septic.Simple

/-! Записка 56. §6. Точность действия на вычетах при любой остаточной характеристике, отличной от двух. -/
namespace Septic.Wild
open Equiv IsLocalRing
variable {E M k : Type} [Field E] [Field M] [Field k] [Algebra E M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {σ : A7 →* (M ≃ₐ[E] M)} {τ : A7 →* (Resid V ≃ₐ[k] Resid V)}
    {x : Label → M} {y : M}
    (h : ∀ g a t, Reduces V a t → Reduces V (σ g a) (τ g t))

include h

theorem unit_ratio (g : A7) (he : σ g y = y⁻¹) (hy : y ≠ 0) :
    ∃ t : Resid V, Reduces V y t ∧ t ≠ 0 := by
  have hh {a : M} (ha : a ∈ V) : σ g a ∈ V := by
    obtain ⟨u,hu,_⟩ := h g a _ ⟨⟨a,ha⟩,rfl,rfl⟩
    rw [← hu]
    exact u.property
  have ha : y ∈ V := by
    rcases V.mem_or_inv_mem y with hz|hz
    · exact hz
    simpa only [map_inv₀,he,inv_inv] using hh hz
  have hb : y⁻¹ ∈ V := he ▸ hh ha
  let a : V := ⟨y,ha⟩
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨⟨_,hb⟩,Subtype.ext (mul_inv_cancel₀ hy)⟩
  exact ⟨_,⟨a,rfl,rfl⟩,(residue_ne_zero_iff_isUnit a).mpr hu⟩

theorem residue_faithful (h₂ : (2 : Resid V) ≠ 0)
    (hi : Function.Injective x) (hx : ∀ g i, σ g (x i) = x (g • i)) :
    Function.Injective τ := by
  let g : A7 := ⟨swap 0 2 * swap 1 3,by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),neg_mul_neg,one_mul]⟩
  let s : A7 := ⟨swap 0 1 * swap 4 5,by
    rw [Perm.mem_alternatingGroup,map_mul,Perm.sign_swap (by decide),
      Perm.sign_swap (by decide),neg_mul_neg,one_mul]⟩
  let z := (x 0-x 1)/(x 2-x 3)
  have hz : z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hi.ne (by decide)))
    (sub_ne_zero.mpr (hi.ne (by decide)))
  have hg : σ g z = z⁻¹ := by
    unfold z
    rw [map_div₀,map_sub,map_sub,hx,hx,hx,hx,inv_div]
    rfl
  have hs : σ s z = -z := by
    unfold z
    rw [map_div₀,map_sub,map_sub,hx,hx,hx,hx,← neg_div,neg_sub]
    rfl
  obtain ⟨t,ht,hn⟩ := unit_ratio h g hg hz
  letI := simple_A7
  rcases τ.normal_ker.eq_bot_or_eq_top with hf|hf
  · exact (MonoidHom.ker_eq_bot_iff τ).mp hf
  have he : τ s = 1 := MonoidHom.mem_ker.mp (by rw [hf];trivial)
  have hu := h s _ _ ht
  rw [hs,he] at hu
  have hv := (Reduces.zero V).sub ht
  rw [zero_sub,zero_sub] at hv
  have hw : -t = t := hv.unique hu
  exact (mul_ne_zero h₂ hn (by linear_combination -hw)).elim

end Septic.Wild
