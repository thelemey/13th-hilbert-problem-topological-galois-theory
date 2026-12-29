import Septic.HasseGaussPolynomial

/-! Записка 55. §6. Два включения для поля вычетов рационального расширения. Предполагается только трансцендентность остатка. -/
namespace Septic.HasseWitt
open Finset IsLocalRing
variable {K M k : Type} [Field K] [Field M] [Field k] [Algebra K M]
    {V : ValuationSubring M} [Algebra k (Resid V)]
    {ι : Type} [Fintype ι] {u : ι → M} {z : ι → Resid V}
open IntermediateField Module Polynomial
open scoped IntermediateField
variable {x : M} {t : Resid V} (h : BaseResidue K k V)
    (hx : Reduces V x t) (ht : Transcendental k t)

def BaseLifts (K k : Type) [Field K] [Field k] [Algebra K M]
    (V : ValuationSubring M) [Algebra k (Resid V)] : Prop :=
  ∀ b : k, ∃ a : K, Reduces V (algebraMap K M a) (algebraMap k (Resid V) b)

include h hx ht in
theorem BaseResidue.gauss : BaseResidue K⟮x⟯ k⟮t⟯ V := by
  intro y b hb
  change Reduces V y.val b at hb
  by_cases hn : y.val = 0
  · rw [hn] at hb
    exact ⟨0,(map_zero _).trans ((Reduces.zero V).unique hb)⟩
  obtain ⟨c,a,_,ha,hA,hr⟩ := h.gauss_ratio hx ht y.val y.property hn
  have hc := hb.div hr ha
  rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hn] at hc
  obtain ⟨d,hd⟩ := h _ _ hc
  have hm : b ∈ k⟮t⟯ := by
    have hh := mul_mem (k⟮t⟯.algebraMap_mem d) hA
    rwa [hd,div_mul_cancel₀ _ ha] at hh
  exact ⟨⟨b,hm⟩,rfl⟩

include hx in
theorem BaseLifts.adjoin (hl : BaseLifts K k V) : BaseLifts K⟮x⟯ k⟮t⟯ V := by
  have hh : BaseLifts K⟮x⟯ k V := by
    intro b
    obtain ⟨a,ha⟩ := hl b
    exact ⟨⟨_,K⟮x⟯.algebraMap_mem a⟩,ha⟩
  intro b
  change ∃ a : K⟮x⟯, Reduces V (a:M) b.val
  refine adjoin_induction k (p:=fun y _ => ∃ a : K⟮x⟯, Reduces V (a:M) y)
    ?_ ?_ ?_ ?_ ?_ b.property
  · intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨⟨x,mem_adjoin_simple_self K x⟩,hx⟩
  · exact hh
  · rintro a b _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,hc.add hd⟩
  · rintro a _ ⟨c,hc⟩
    by_cases ha : a = 0
    · rw [ha,inv_zero]
      exact ⟨0,Reduces.zero V⟩
    exact ⟨c⁻¹,hc.inv ha⟩
  · rintro a b _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,hc.mul hd⟩

end Septic.HasseWitt
