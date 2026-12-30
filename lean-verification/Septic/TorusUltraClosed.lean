import Septic.TorusUltraAlgebraic

/-! Записка 57. §5. Замкнутость относительно алгебраических функций d переменных переходит к ультрастепени. -/
namespace Septic.Torus
open Filter Polynomial IntermediateField
open scoped Classical IntermediateField
variable {I M : Type} [Field M] (U : Ultrafilter I)
variable {k : Type} [Field k] [Algebra k M]

namespace Ultra
variable {A : IntermediateField k M} {d : ℕ}

theorem power_repr {a : Ultra U M} (h : a ∈ power U A) :
    ∃ f : I → M, germHom U f = a ∧ ∀ i, f i ∈ A := by
  obtain ⟨f,rfl,hf⟩ := h
  let g (i : I) := if f i ∈ A then f i else 0
  refine ⟨g,Germ.coe_eq.mpr (hf.mono fun i hi => if_pos hi),?_⟩
  intro i
  unfold g
  split
  · assumption
  exact zero_mem _

theorem closed_power (h : ClosedAt A d) : ClosedAt (power U A) d := by
  intro D hd ht a ha
  obtain ⟨y,hy,hz⟩ := reduce_arguments ht ha
  choose f hf hm using fun j => power_repr U (hd (hy (Set.mem_range_self j)))
  let B (i : I) := adjoin k (Set.range fun j => f j i)
  have he : adjoin k (Set.range y) ≤ product U B := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    rw [← hf]
    exact (mem_product U).mpr (Eventually.of_forall fun i =>
      subset_adjoin k _ (Set.mem_range_self j))
  obtain ⟨x,rfl⟩ := representative U a
  have hx : IsAlgebraic (product U B) (germHom U x) :=
    transport_algebraic (RingHom.id _) (fun z : adjoin k (Set.range y) =>
      algebraic_mem_of (he z.property)) hz
  apply (mem_product U (A:=fun _ => A)).mpr
  refine (algebraic_at U B hx).mono (fun i hi => h (B i) ?_ ?_ _ hi)
  · exact adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => hm j i)
  simpa using trdeg_generators k (fun j => f j i)

end Ultra

end Septic.Torus
