import Septic.CostDirections
import Septic.CostRadialValue

/-! Записка 60. §4. Специализация, тривиальная на поле направлений. -/
namespace Septic.Cost
open IntermediateField
open scoped Classical IntermediateField
variable {k M I : Type} [Field k] [Field M] [Algebra k M] {x : I → M} {c : I → k} {a : I}

variable {V : ValuationSubring M}

theorem direction_place [Finite I] (hi : AlgebraicIndependent k x) (c : I → k) (a : I) :
    ∃ (V : ValuationSubring M) (j : directions x c a →+* Resid V),
      (∀ b, Reduces V (algebraMap (directions x c a) M b) (j b)) ∧
      Reduces V (offset x c a) 0 := by
  let B := directions x c a
  have hh : AlgebraicIndependent B (fun _ : Fin 1 => offset x c a) :=
    (algebraicIndependent_singleton_iff 0).mpr (offset_transcendental hi c a)
  obtain ⟨V,j,hb,ht⟩ := specialize hh (fun _ => 0)
  exact ⟨V,j,hb,by simpa using ht 0⟩

theorem direction_reduce (hi : AlgebraicIndependent k x)
    {j : directions x c a →+* Resid V}
    (hb : ∀ b, Reduces V (algebraMap (directions x c a) M b) (j b))
    (ht : Reduces V (offset x c a) 0) :
    ∃ f : k →+* Resid V, (∀ b, Reduces V (algebraMap k M b) (f b)) ∧
      ∀ i, Reduces V (x i) (f (c i)) := by
  let B := directions x c a
  let f := j.comp (algebraMap k B)
  have hc : ∀ b, Reduces V (algebraMap k M b) (f b) := fun b => hb (algebraMap k B b)
  refine ⟨f,hc,fun i => ?_⟩
  have he : Reduces V (direction x c a i * offset x c a + algebraMap k M (c i))
      (j ⟨_,direction_mem x c a i⟩ * 0 + f (c i)) :=
    ((hb ⟨_,direction_mem x c a i⟩).mul ht).add (hc _)
  rwa [from_direction hi,mul_zero,zero_add] at he

theorem direction_span (hi : AlgebraicIndependent k x) (c : I → k) (a : I) :
    adjoin k (Set.range x) ≤
      (IntermediateField.adjoin (directions x c a) {offset x c a}).restrictScalars k := by
  let B := directions x c a
  let L := B⟮offset x c a⟯
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  rw [← from_direction hi c a i]
  exact L.add_mem (L.mul_mem (L.algebraMap_mem (⟨_,direction_mem x c a i⟩ : B))
    (mem_adjoin_simple_self B _)) ((L.restrictScalars k).algebraMap_mem _)

end Septic.Cost
