import Septic.CanonicalBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 45, теорема 1 в терминах канонической степени.
В поле M остаются исходные коэффициенты. Замыкаем константы
кривой в алгебраическом замыкании M. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra E M]
    [Algebra k M] [IsScalarTower k E M] [CharZero E]

theorem fg_finite_extension [FiniteDimensional E M] (hf : (⊤ : IntermediateField k E).FG) :
    (⊤ : IntermediateField k M).FG := by
  let j := IsScalarTower.toAlgHom k E M
  obtain ⟨s,hs,he⟩ := fg_def.mp hf
  obtain ⟨x,hx⟩ := Field.exists_primitive_element E M
  let B := insert x (j '' s)
  let T := adjoin k B
  have hh : j.fieldRange ≤ T := by
    have hu : j.fieldRange = adjoin k (j '' s) := by
      rw [← adjoin_map,he]
      ext a
      exact ⟨fun ⟨b,hb⟩ => ⟨b,trivial,hb⟩,fun ⟨b,_,hb⟩ => ⟨b,hb⟩⟩
    rw [hu]
    exact adjoin_le_iff.mpr (fun b hb => subset_adjoin k B (Set.mem_insert_of_mem _ hb))
  refine fg_def.mpr ⟨B,(hs.image _).insert _,eq_top_iff.mpr fun a _ => ?_⟩
  have ha : a ∈ E⟮x⟯ := by rw [hx];trivial
  refine adjoin_induction E (p := fun b _ => b ∈ T) ?_ ?_ ?_ ?_ ?_ ha
  · rintro b (rfl : b = x)
    exact subset_adjoin k B (Set.mem_insert _ _)
  · exact fun b => hh (show j b ∈ j.fieldRange from ⟨b,rfl⟩)
  · exact fun _ _ _ _ => T.add_mem
  · exact fun _ _ => T.inv_mem
  · exact fun _ _ _ _ => T.mul_mem

variable [CharZero k] [IsAlgClosed k] [CharZero M]

noncomputable abbrev signsMap (k M : Type) [Field k] [Field M] [Algebra k M] :=
  IsScalarTower.toAlgHom k M (AlgebraicClosure M)

noncomputable abbrev signsCurve (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  geometricFiber (signsMap k M) y

noncomputable abbrev signsConstants (k : Type) [Field k] [Algebra k M] (y : Label → M) :=
  fiberBase k (fiberEmbedding (signsMap k M) y ∘ y)

theorem septic_signs [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))
    {y : Label → M} (hy : PermutesSeven ρ y) (hi : Function.Injective y)
    (hf : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3)
    (hr : crossRank k y = 3) (hz : crossRank k (fun i => y i ^ 2) = 2) :
    CanonicalBounds (signsConstants k y) (signsCurve k y) (HasHamilton y) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hm : Algebra.trdeg k M = 3 := by
    rw [← trdeg_add_eq k E,trdeg_eq_zero (R := E),add_zero,ht]
  have hu : Algebra.trdeg k (AlgebraicClosure M) = 3 := by
    rw [← trdeg_add_eq k M,trdeg_eq_zero (R := M),add_zero,hm]
  exact geometric_bounds (signsMap k M) (fun g => ⟨(ρ g).restrictScalars k,hy g⟩) hi
    (fg_finite_extension hf) hm hu hr hz

end Septic
