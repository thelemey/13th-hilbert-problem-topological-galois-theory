import Septic.SepticGenus
import Septic.FiniteFrame

/-! Записка 45, применение. Поле геометрического слоя определяется
двойными отношениями конечных значений и исходным полем функций. -/
namespace Septic
open IntermediateField
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {x y : Label → M} {z : Label → Ω}

theorem ProjectivePair.rank_eq (k : Type) [Field k] [Algebra k M] (h : ProjectivePair x y) :
    crossRank k y = crossRank k x := by
  unfold crossRank crossField
  rw [h.normalized_eq]

noncomputable def genusOver (j : M →ₐ[k] Ω) (D : IntermediateField k Ω) : ℕ :=
  let C := (algebraicClosure D Ω).restrictScalars k
  let G := C ⊔ j.fieldRange
  gapGenus (C.comap G.val) G

noncomputable def targetGenus (j : M →ₐ[k] Ω) (z : Label → Ω) : ℕ :=
  genusOver j (crossField k z)

theorem target_genus_eq (j : M →ₐ[k] Ω)
    (hp : ProjectivePair (fun i => (j ∘ y) i ^ 2) z) :
    targetGenus j z =
      gapGenus (fiberBase k (fiberEmbedding j y ∘ y)) (geometricFiber j y) := by
  have he : crossField k z = crossField k (fun i => (j ∘ y) i ^ 2) := by
    unfold crossField
    rw [hp.normalized_eq]
  have hc : (fiberBase k (j ∘ y)).comap (geometricFiber j y).val =
      fiberBase k (fiberEmbedding j y ∘ y) := by
    rw [← geometric_constants j y]
    ext a
    change (a : Ω) ∈ (fiberBase k (fiberEmbedding j y ∘ y)).map (geometricFiber j y).val ↔ _
    exact ⟨fun ⟨b,hb,hb'⟩ => (Subtype.ext hb' : b = a) ▸ hb,fun ha => ⟨a,ha,rfl⟩⟩
  unfold targetGenus
  rw [he]
  change gapGenus ((fiberBase k (j ∘ y)).comap (geometricFiber j y).val) (geometricFiber j y) = _
  rw [hc]

theorem target_genus [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [CharZero Ω]
    (j : M →ₐ[k] Ω) (r : Realizes k y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k M).FG) (ht : Algebra.trdeg k M = 3)
    (hu : Algebra.trdeg k Ω = 3) (hr : crossRank k y = 3) (hh : HasHamilton y)
    (hp : ProjectivePair (fun i => (j ∘ y) i ^ 2) z) (hz : crossRank k z = 2) :
    15 ≤ targetGenus j z := by
  rw [target_genus_eq j hp]
  have he := ((square_rank_map j y).symm.trans (hp.rank_eq k).symm).trans hz
  exact (geometric_genus j r hi hf ht hu hr he).2 hh

end Septic
