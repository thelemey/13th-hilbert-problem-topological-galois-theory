import Septic.GeometricFiber
import Septic.CurveSupport

/-! Записка 45. После алгебраического расширения констант
семёрка сохраняет оба ранга. Геометрическое поле конечно порождено
и одномерно над новым полем констант. -/
namespace Septic
open IntermediateField
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {y : Label → M} {G : IntermediateField k Ω}

theorem geometric_fg (j : M →ₐ[k] Ω) (y : Label → M)
    (hf : (⊤ : IntermediateField k M).FG) :
    (⊤ : IntermediateField (fiberBase k (fiberEmbedding j y ∘ y)) (geometricFiber j y)).FG := by
  let G := geometricFiber j y
  let J := fiberEmbedding j y
  let D := fiberBase k (J ∘ y)
  obtain ⟨s,hs,he⟩ := fg_def.mp hf
  have hh : (adjoin k (J '' s)).map G.val = j.fieldRange := by
    rw [adjoin_map,Set.image_image]
    change adjoin k (j '' s) = j.fieldRange
    rw [← adjoin_map,he]
    ext a
    exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨x,trivial,hx⟩⟩
  have hl : D ⊔ adjoin k (J '' s) = ⊤ := by
    apply lift_injective G
    rw [lift_top]
    change (D ⊔ adjoin k (J '' s)).map G.val = G
    rw [IntermediateField.map_sup,hh]
    exact congrArg (· ⊔ j.fieldRange) (geometric_constants j y)
  refine fg_def.mpr ⟨J '' s,hs.image _,eq_top_iff.mpr fun a _ => ?_⟩
  change a ∈ (adjoin D (J '' s)).restrictScalars k
  rw [restrictScalars_adjoin_eq_sup,hl]
  trivial

theorem square_rank_map (j : M →ₐ[k] Ω) (y : Label → M) :
    crossRank k (fun i => (j ∘ y) i ^ 2) = crossRank k (fun i => y i ^ 2) := by
  have he : (fun i => (j ∘ y) i ^ 2) = j ∘ (fun i => y i ^ 2) :=
    funext fun i => (map_pow j (y i) 2).symm
  rw [he,crossRank_map]

theorem geometric_dimension (j : M →ₐ[k] Ω) (y : Label → M)
    (ht : Algebra.trdeg k M = 3) (hu : Algebra.trdeg k Ω = 3) :
    Algebra.trdeg k (geometricFiber j y) = 3 := by
  have hl := trdeg_le_of_injective (fiberEmbedding j y) (fiberEmbedding j y).injective
  have hh := trdeg_le_of_injective (geometricFiber j y).val (geometricFiber j y).val.injective
  exact le_antisymm (hh.trans hu.le) (ht.ge.trans hl)

theorem geometric_curve (j : M →ₐ[k] Ω) (y : Label → M)
    (hf : (⊤ : IntermediateField k M).FG) (ht : Algebra.trdeg k M = 3)
    (hu : Algebra.trdeg k Ω = 3) (hz : crossRank k (fun i => y i ^ 2) = 2) :
    CurveField (fiberBase k (fiberEmbedding j y ∘ y)) (geometricFiber j y) :=
  ⟨geometric_fg j y hf,(fiber_base (geometric_dimension j y ht hu)
    ((square_rank_map (fiberEmbedding j y) y).trans hz)).2.1⟩

end Septic
