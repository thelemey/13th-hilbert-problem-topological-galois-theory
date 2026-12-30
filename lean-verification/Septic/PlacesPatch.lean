import Septic.PlacesExtend
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Clopen

/-! Записка 59. §4. Пространство колец нормирований замкнуто в булевом кубе. -/
namespace Septic.Places
open HasseWitt Set Topology
open scoped Classical
variable {K Ω : Type} [Field K] [Field Ω]

noncomputable def bits (V : ValuationSubring Ω) (z : Ω) : Bool := decide (z ∈ V)

@[simp] theorem bits_iff (V : ValuationSubring Ω) (z : Ω) : bits V z = true ↔ z ∈ V :=
  decide_eq_true_iff

theorem bits_injective : Function.Injective (bits (Ω:=Ω)) := by
  intro V W h
  ext x
  rw [← bits_iff,h,bits_iff]

theorem three_coordinates {t : Ω → Bool} (ht : t ∈ closure (range bits))
    (x y z : Ω) (P : Bool → Bool → Bool → Prop)
    (h : ∀ V, P (bits V x) (bits V y) (bits V z)) : P (t x) (t y) (t z) := by
  let f (u : Ω → Bool) := (u x,u y,u z)
  have hc : Continuous f := (continuous_apply x).prodMk
    ((continuous_apply y).prodMk (continuous_apply z))
  let S := {a : Bool × Bool × Bool | P a.1 a.2.1 a.2.2}
  have hs : range bits ⊆ f ⁻¹' S := by
    rintro _ ⟨V,rfl⟩
    exact h V
  exact closure_minimal hs ((isClosed_discrete S).preimage hc) ht

theorem closed_bits : IsClosed (range (bits (Ω:=Ω))) := by
  apply isClosed_of_closure_subset
  intro t ht
  let W : ValuationSubring Ω :=
    { carrier := {x | t x = true}
      zero_mem' := three_coordinates ht 0 0 0 (fun a _ _ => a = true) (by simp)
      one_mem' := three_coordinates ht 1 1 1 (fun a _ _ => a = true) (by simp)
      add_mem' := fun {x y} => three_coordinates ht x y (x+y)
        (fun a b c => a = true → b = true → c = true)
        (fun V => by simp only [bits_iff]; exact V.add_mem x y)
      mul_mem' := fun {x y} => three_coordinates ht x y (x*y)
        (fun a b c => a = true → b = true → c = true)
        (fun V => by simp only [bits_iff]; exact V.mul_mem x y)
      neg_mem' := fun {x} => three_coordinates ht x x (-x)
        (fun a _ c => a = true → c = true)
        (fun V => by simp only [bits_iff]; exact V.neg_mem x)
      mem_or_inv_mem' := fun x => three_coordinates ht x x x⁻¹
        (fun a _ c => a = true ∨ c = true)
        (fun V => by simp only [bits_iff]; exact V.mem_or_inv_mem x) }
  refine ⟨W,funext fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact bits_iff W x

scoped instance patchTopology : TopologicalSpace (ValuationSubring Ω) :=
  TopologicalSpace.induced bits inferInstance

theorem embedding_bits : IsClosedEmbedding (bits (Ω:=Ω)) :=
  ⟨IsEmbedding.induced bits_injective,closed_bits⟩

scoped instance patchCompact : CompactSpace (ValuationSubring Ω) := embedding_bits.compactSpace

scoped instance patchHausdorff : T2Space (ValuationSubring Ω) := embedding_bits.isEmbedding.t2Space

end Septic.Places
