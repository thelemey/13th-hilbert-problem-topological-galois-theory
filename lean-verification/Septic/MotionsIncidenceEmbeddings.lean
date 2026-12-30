import Septic.MotionsIncidenceTransport

/-! Записка 61. §6. Две точки общего сечения на одной карте сопряжены над полем матрицы. -/
namespace Septic.Motions
open Finset MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {k M I J : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [Fintype J]
    {A : I × J → M} {z w : I → M} {H : J → MvPolynomial I k} {j : J}

omit [Fintype I] in
theorem Incident.same_matrix {C : I × J → M} (h : Incident H A z)
    (hj : aeval z (H j) ≠ 0) (hc : Incident H C z)
    (he : ∀ i q, q ≠ j → C (i,q) = A (i,q)) : C = A := by
  funext p
  obtain ⟨i,q⟩ := p
  by_cases hq : q = j
  · subst q
    rw [h.recover hj,hc.recover hj]
    congr 2
    exact sum_congr rfl fun q hq => by rw [he i q (mem_erase.mp hq).1]
  exact he i q hq

omit [Fintype I] [Fintype J] in
theorem cut_base_fixed {f : cutPoint k A z →ₐ[k] M}
    (hf : f ∘ cutMatrix k A z = A) :
    ∀ a : cutBase k A, f (algebraMap (cutBase k A) (cutPoint k A z) a) = a.val := by
  let L := cutBase k A
  let N := cutPoint k A z
  let g := f.comp (IsScalarTower.toAlgHom k L N)
  have he (a : M) (ha : a ∈ adjoin k (Set.range A)) : g ⟨a,ha⟩ = a := by
    induction ha using adjoin_induction with
    | mem a ha =>
      obtain ⟨p,rfl⟩ := ha
      exact congrFun hf p
    | algebraMap a => exact g.commutes a
    | add a b ha hb h1 h2 => exact (map_add g ⟨a,ha⟩ ⟨b,hb⟩).trans (congrArg₂ (·+·) h1 h2)
    | inv a ha h1 => exact (map_inv₀ g ⟨a,ha⟩).trans (congrArg Inv.inv h1)
    | mul a b ha hb h1 h2 => exact (map_mul g ⟨a,ha⟩ ⟨b,hb⟩).trans (congrArg₂ (·*·) h1 h2)
  exact fun a => he a a.property

theorem Incident.embeddings (h : Incident H A z) (hj : aeval z (H j) ≠ 0)
    (hw : Incident H A w) (hj' : aeval w (H j) ≠ 0) (hi : AlgebraicIndependent k A) :
    ∃ f : cutPoint k A z →ₐ[cutBase k A] M, f ∘ cutCoords k A z = w := by
  obtain ⟨g,hf⟩ := tuple_hom (h.exchange hj hi) (hw.exchange hj' hi) (h.field_eq hj)
  let f : cutPoint k A z →ₐ[k] M := g
  have he : f ∘ cutCoords k A z = w := by
    funext i
    have hu := hf (i,j) (cutCoords k A z i) (by simp [exchangeColumn];rfl)
    simpa only [exchangeColumn,if_true] using hu
  have hh := h.map f
  rw [he] at hh
  have ha : f ∘ cutMatrix k A z = A := by
    apply hw.same_matrix hj' hh
    intro i q hq
    have hu := hf (i,q) (cutMatrix k A z (i,q)) (by simp [exchangeColumn,hq];rfl)
    simpa only [exchangeColumn,if_neg hq] using hu
  exact ⟨⟨f.toRingHom,cut_base_fixed ha⟩,he⟩

end Septic.Motions
