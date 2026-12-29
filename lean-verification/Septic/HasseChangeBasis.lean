import Septic.AlgebraicTransport
import Septic.HasseGaussPair
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.LinearCombination

/-! Записка 55. §6. Независимость вычетов после невырожденной замены поперечных координат над k(t). -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M]

theorem independent_top {ι : Type} [Finite ι] {x y : ι → M}
    (hi : AlgebraicIndependent k x) (he : adjoin k (Set.range y) = ⊤) :
    AlgebraicIndependent k y := by
  have ha : Algebra.IsAlgebraic (adjoin k (Set.range y)) M :=
    ⟨fun z => algebraic_mem_of (show z ∈ adjoin k (Set.range y) by rw [he];trivial)⟩
  letI := IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y
    hi.cardinalMk_le_trdeg).1

theorem independent_generators {ι : Type} [Finite ι] {x y : ι → M}
    (hi : AlgebraicIndependent k x) (h : ∀ i, x i ∈ adjoin k (Set.range y)) :
    AlgebraicIndependent k y := by
  let U := adjoin k (Set.range y)
  let Y (i) : U := ⟨y i,subset_adjoin k _ (Set.mem_range_self i)⟩
  let X (i) : U := ⟨x i,h i⟩
  have he : adjoin k (Set.range Y) = ⊤ := by
    apply IntermediateField.map_injective U.val
    rw [adjoin_map,← Set.range_comp]
    rw [show U.val ∘ Y = y from rfl]
    change U = _
    ext z
    exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨a,_,rfl⟩;exact a.property⟩
  have hx : AlgebraicIndependent k (U.val ∘ X) := by rw [show U.val ∘ X = x from rfl];exact hi
  have hy : AlgebraicIndependent k Y :=
    independent_top ((U.val.algebraicIndependent_iff U.val.injective).mp hx) he
  rw [← show U.val ∘ Y = y from rfl]
  exact (U.val.algebraicIndependent_iff U.val.injective).mpr hy

theorem independent_change {t p q a b c d u v e f : M}
    (hi : AlgebraicIndependent k ![t,p,q])
    (ha : a ∈ k⟮t⟯) (hb : b ∈ k⟮t⟯) (hc : c ∈ k⟮t⟯) (hd : d ∈ k⟮t⟯)
    (he : e ∈ k⟮t⟯) (hf : f ∈ k⟮t⟯) (h : a*d-b*c ≠ 0)
    (hu : u*e = a*p+b*q) (hv : v*f = c*p+d*q) :
    AlgebraicIndependent k ![t,u,v] := by
  let L := adjoin k (Set.range ![t,u,v])
  have hm (i) : ![t,u,v] i ∈ L := subset_adjoin k _ (Set.mem_range_self i)
  have ht : k⟮t⟯ ≤ L := adjoin_simple_le_iff.mpr (hm 0)
  have hx : u*e ∈ L := mul_mem (hm 1) (ht he)
  have hy : v*f ∈ L := mul_mem (hm 2) (ht hf)
  have hz : a*d-b*c ∈ L := ht (sub_mem (mul_mem ha hd) (mul_mem hb hc))
  apply independent_generators hi
  intro i
  fin_cases i
  · exact hm 0
  · have hp : (d*(u*e)-b*(v*f))/(a*d-b*c) = p := by
      apply (div_eq_iff h).mpr
      linear_combination d*hu-b*hv
    exact hp ▸ div_mem (sub_mem (mul_mem (ht hd) hx) (mul_mem (ht hb) hy)) hz
  have hq : (a*(v*f)-c*(u*e))/(a*d-b*c) = q := by
    apply (div_eq_iff h).mpr
    linear_combination a*hv-c*hu
  exact hq ▸ div_mem (sub_mem (mul_mem (ht ha) hy) (mul_mem (ht hc) hx)) hz

end Septic.HasseWitt
