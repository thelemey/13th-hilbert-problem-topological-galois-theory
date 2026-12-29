import Septic.ShiftParameters
import Septic.CurveFrame

/-! Записка 49, §7. Сдвиги сохраняют всё поле констант
слоя, включая относительное алгебраическое замыкание. -/
namespace Septic.ConstantCurve
open IntermediateField Deformation
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {p q : M} {D : IntermediateField k M}

theorem in_pair (k : Type) [Field k] [Algebra k M] (p q : M) :
    p ∈ pairBase k p q ∧ q ∈ pairBase k p q :=
  ⟨(algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨p,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯),
    (algebraicClosure k⟮p,q⟯ M).algebraMap_mem (⟨q,subset_adjoin k _ (by simp)⟩ : k⟮p,q⟯)⟩

theorem maximal_pair (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3)
    {A : IntermediateField k M} (ha : Algebra.trdeg k A = 2) (hp : p ∈ A) (hq : q ∈ A) :
    A ≤ pairBase k p q := by
  intro x hx
  obtain ⟨_,_,hf⟩ := pair_fiber hi hm
  let F := pairBase k p q
  have ht : IsAlgebraic F x := by
    by_contra ht
    obtain ⟨hp',hq'⟩ := in_pair k p q
    have hu := triple hi hp' hq' ht
    let u : Fin 3 → A := ![⟨p,hp⟩,⟨q,hq⟩,⟨x,hx⟩]
    have hh : AlgebraicIndependent k u := by
      apply AlgebraicIndependent.of_comp A.val
      rw [show A.val ∘ u = ![p,q,x] by funext i; fin_cases i <;> rfl]
      exact hu
    have hn := hh.cardinalMk_le_trdeg
    rw [ha] at hn
    norm_num at hn
  obtain ⟨z,rfl⟩ := mem_bot.mp (hf ▸ (mem_algebraicClosure_iff.mpr ht))
  exact z.property

theorem shift_constants (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3)
    (i : ℕ) (σ : M ≃ₐ[k] M) (hp : σ p = shifted p q i) (hq : σ q = q) :
    let F := pairBase k p q
    (∀ x ∈ F, σ x ∈ F) ∧ (∀ x ∈ F, σ.symm x ∈ F) := by
  intro F
  obtain ⟨ha,hb⟩ := in_pair k p q
  have h (e : M ≃ₐ[k] M) (hc : p ∈ F.map e.toAlgHom) (hd : q ∈ F.map e.toAlgHom) :
      ∀ x ∈ F, e x ∈ F := fun _ hx =>
    maximal_pair hi hm ((F.equivMap e.toAlgHom).trdeg_eq.symm.trans (pair_dimension hi)) hc hd
      ⟨_,hx,rfl⟩
  constructor
  · apply h
    · exact ⟨p-i*q,F.sub_mem ha (F.mul_mem (F.natCast_mem _) hb),by
        change σ (p-i*q) = p
        rw [map_sub,map_mul,map_natCast,hp,hq,shifted,add_sub_cancel_right]⟩
    exact ⟨q,hb,hq⟩
  · apply h
    · exact ⟨σ p,by rw [hp]; exact F.add_mem ha (F.mul_mem (F.natCast_mem _) hb),
        σ.symm_apply_apply _⟩
    exact ⟨σ q,hq.symm ▸ hb,σ.symm_apply_apply _⟩

end Septic.ConstantCurve
