import Septic.PriceCutGenMatrices
import Septic.PriceCutGenZero
import Septic.PriceCutGenField

/-! Записка 58. §3. Аффинная карта и конечное исключительное множество. -/
namespace Septic.Price
open Cost Descent Finset Module IntermediateField
open scoped Classical IntermediateField
namespace CutGen
variable {k M : Type} [Field k] [Field M] [Algebra k M] {n s : ℕ}
variable {G : Type} [Group G] {R : Rep n M G} {x y z a b : Vec n M} {g : G}
    {c : G → Fin n → Fin n → k} {L E : IntermediateField k M}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 95000
variable {S : Set (Vec n M)}

def Chart (k : Type) [Field k] [Algebra k M] (R : Rep n M G) (S : Set (Vec n M)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (w : Fin n → A),
    Algebra.trdeg k A ≤ 1 ∧ (∃ f : A →ₐ[k] M, f ∘ w ≠ 0 ∧ Free R (f ∘ w)) ∧
    ∀ x ∈ S, ∃ f : A →ₐ[k] M, Ray (f ∘ w) x

def Exceptions (R : Rep n M G) (S : Set (Vec n M)) : Prop :=
  ∃ B : Set (Vec n M), B.Finite ∧ (∀ b ∈ B, b ≠ 0) ∧
    ∀ x ∈ S, x ≠ 0 → ¬Free R x → ∃ b ∈ B, Ray b x

theorem Chart.field (h : Chart k R S) (hx : x ∈ S) :
    ∃ (L : IntermediateField k M) (y : Vec n M),
      Algebra.trdeg k L ≤ 1 ∧ Ray y x ∧ ∀ i, y i ∈ L := by
  obtain ⟨A,_,_,_,w,ht,_,hs⟩ := h
  obtain ⟨f,hf⟩ := hs _ hx
  obtain ⟨L,hl,ha⟩ := field_bound ht f
  exact ⟨L,f ∘ w,hl,hf,fun _ => ha _⟩

theorem Chart.exceptions [Finite G] (h : Chart k R S) (hc : Over R c) : Exceptions R S := by
  obtain ⟨A,_,_,_,w,ht,⟨f,hf,hg⟩,hs⟩ := h
  let T := {g : G // g ≠ 1}
  choose i j he using fun g : T => hc.minor_ne f hf hg g.property
  let z (g : T) := minor c g.val w (i g) (j g)
  let Z (g : T) := {y : Vec n M | ∃ v : A →ₐ[k] M, v (z g) = 0 ∧ v ∘ w = y}
  have hh : (⋃ g, Z g).Finite := Set.finite_iUnion fun g => finite_zeros M ht (he g) w
  refine ⟨{b ∈ ⋃ g, Z g | b ≠ 0},hh.subset (fun _ h => h.1),fun _ h => h.2,?_⟩
  intro x hx hn hb
  obtain ⟨v,hv⟩ := hs _ hx
  have hh' : ¬Free R (v ∘ w) := fun h => hb (hv.free h)
  unfold Free at hh'
  push_neg at hh'
  obtain ⟨g,hr,hn'⟩ := hh'
  let t : T := ⟨g,hn'⟩
  exact ⟨v ∘ w,⟨Set.mem_iUnion.mpr ⟨t,v,hc.minor_zero v (i t) (j t) hr,rfl⟩,
    hv.symm.ne_zero hn⟩,hv⟩

end CutGen

end Septic.Price
