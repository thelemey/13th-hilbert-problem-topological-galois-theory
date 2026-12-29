import Septic.NinetyCurve
import Septic.PolynomialCriterion

/-! Записка 52. Доминантность проекции общего сечения из действия на корнях. -/
namespace Septic.Ninety
open IntermediateField Polynomial
open scoped IntermediateField
variable {k N : Type} [Field k] [Field N] [Algebra k N] {l : k} {s : N}
    {z : Label → N}

theorem moving_transcendental [IsAlgClosed k]
    (hi : Function.Injective z) (hp : ∀ i, f (algebraMap k N l) (z i) = s)
    (ha : ∀ g : A7, ∃ γ : N ≃ₐ[k] N, ∀ i, γ (z i) = z (g • i)) :
    Transcendental k s := by
  intro hs
  have hc := eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k N)
  have he := mem_algebraicClosure_iff.mpr hs
  rw [hc] at he
  obtain ⟨a,rfl⟩ := mem_bot.mp he
  have hh : IsAlgebraic k (z 0) := by
    refine ⟨poly l a,(poly_monic l a).ne_zero,?_⟩
    rw [← eval_map_algebraMap,map_poly,eval_poly,hp,sub_self]
  have hz := mem_algebraicClosure_iff.mpr hh
  rw [hc] at hz
  obtain ⟨c,hc'⟩ := mem_bot.mp hz
  obtain ⟨g,hg⟩ := moveLabel 0 1
  obtain ⟨γ,hγ⟩ := ha g
  have hm := hγ 0
  rw [hg,← hc',γ.commutes,hc'] at hm
  exact (by decide : (0 : Label) ≠ 1) (hi hm)

theorem model_inside [IsAlgClosed k] (hl : Parameter l)
    (hi : Function.Injective z) (hp : ∀ i, f (algebraMap k N l) (z i) = s)
    (ha : ∀ g : A7, ∃ γ : N ≃ₐ[k] N, ∀ i, γ (z i) = z (g • i)) :
    ∃ r : labelField k z, r.val = s ∧ Model l r (labelIn k z) := by
  let L := labelField k z
  let u := labelIn k z
  let r := f (algebraMap k L l) (u 0)
  have hr : (r : N) = s := hp 0
  have ht := moving_transcendental hi hp ha
  have hu : Function.Injective u := fun _ _ h => hi (congrArg Subtype.val h)
  have hf (i) : f (algebraMap k L l) (u i) = r :=
    L.val.injective ((hp i).trans hr.symm)
  exact ⟨r,hr,hl,fun h => ht (hr ▸ h.algHom L.val),hu,factor hu hf,labelIn_generate k z⟩

end Septic.Ninety
