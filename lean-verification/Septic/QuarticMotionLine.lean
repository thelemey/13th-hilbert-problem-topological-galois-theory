import Septic.QuarticMotionMinors

/-! Записка 62. §4. Первое столкновение задаёт уравнения прямой над базой. Второе локализует Y. -/
namespace Septic.QuarticMotion
open Polynomial Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}
variable {Y Z p' : Label → M} {r : constants D →+* Resid V}

open IntermediateField
open scoped IntermediateField

def Diagonals (D : Derivation k M M) (Z : Label → M) : Prop :=
  ∀ i j : Label, i ≠ j → ∃ p : Label → M, BasePoint D Z p ∧ p i = p j

theorem Stable.line (hs : Stable D Y Z) (h₀ : Y 0 = 0) (h₁ : Y 1 = 1)
    (hy : ∀ l, D (Y l) = 0) (hz : Diagonals D Z) :
    ∃ (e : Label) (q : Label → M), e ≠ 0 ∧ (∀ l, q l ∈ (⊥ : IntermediateField k M)) ∧
      ∀ p : Label → M, BasePoint D Z p → ∀ l, minor Y p l = q l * minor Y p e := by
  obtain ⟨p,hp,he⟩ := hz 0 1 (by decide)
  obtain ⟨e,hn⟩ := hp.2.1
  have hm := hp.nonzero hy he hn
  let q := fun l => minor Y Z l / minor Y Z e
  have ht (t : Label → M) (hh : BasePoint D Z t) (l : Label) :
      minor Y t l = q l * minor Y t e :=
    hh.transfer hy (hs.minors h₀ h₁ hy l e) (div_mul_cancel₀ _ hm).symm
  refine ⟨e,q,fun h => hn (congrArg p h),?_,ht⟩
  intro l
  have hh := ht p hp l
  simp only [minor,← he,sub_self,zero_mul,sub_zero] at hh
  rw [← (div_eq_iff (sub_ne_zero.mpr hn)).mpr hh]
  exact div_mem (sub_mem (hp.1 l) (hp.1 0)) (sub_mem (hp.1 e) (hp.1 0))

theorem Stable.generator (hs : Stable D Y Z) (h₀ : Y 0 = 0) (h₁ : Y 1 = 1)
    (hy : ∀ l, D (Y l) = 0) (hz : Diagonals D Z) :
    ∃ e : Label, ∀ l, Y l ∈ k⟮Y e⟯ := by
  obtain ⟨e,q,he,hq,ht⟩ := hs.line h₀ h₁ hy hz
  obtain ⟨p,hp,hm⟩ := hz 0 e he.symm
  have hh := ht p hp
  simp only [minor,← hm,sub_self] at hh
  have hn : p 1 - p 0 ≠ 0 := by
    intro h
    obtain ⟨l,hl⟩ := hp.2.1
    exact hl (sub_eq_zero.mp (by simpa [h] using hh l))
  refine ⟨e,fun l => ?_⟩
  have hf : Y l = (p l - p 0)/(p 1 - p 0) + q l * Y e := by
    rw [← sub_eq_iff_eq_add,eq_div_iff hn]
    linear_combination -(hh l)
  rw [hf]
  have hmem : (⊥ : IntermediateField k M) ≤ k⟮Y e⟯ := bot_le
  exact add_mem (hmem (div_mem (sub_mem (hp.1 l) (hp.1 0)) (sub_mem (hp.1 1) (hp.1 0))))
    (mul_mem (hmem (hq l)) (mem_adjoin_simple_self k _))

end Septic.QuarticMotion
