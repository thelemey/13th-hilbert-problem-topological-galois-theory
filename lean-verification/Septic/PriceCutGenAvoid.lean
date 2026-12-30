import Septic.PriceCutGenDense
import Septic.PriceCutGenCurve

/-! Записка 58. §3. Гиперплоскости, обходящие заданное конечное множество. -/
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

open MvPolynomial
variable {W : Submodule k (Vec n M)} {B : Set (Vec n M)}

noncomputable def equation (x : Vec n M) : MvPolynomial (Fin n) M :=
  ∑ i, X i * C (x i)

theorem equation_eval (a x : Vec n M) : eval a (equation x) = dotProduct a x := by
  simp only [equation,map_sum,map_mul,eval_C,eval_X,dotProduct]

theorem equation_ne (hx : x ≠ 0) : equation x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  intro he
  have hh := equation_eval (Pi.single i 1) x
  rw [he,map_zero,single_dotProduct,one_mul] at hh
  exact hi hh.symm

theorem avoid [Infinite k] (hw : Submodule.span M (W : Set (Vec n M)) = ⊤)
    (hf : B.Finite) (hb : ∀ b ∈ B, b ≠ 0)
    {p : MvPolynomial (Fin n) M} (hp : p ≠ 0) :
    ∃ a ∈ W, eval a p ≠ 0 ∧ ∀ b ∈ B, dotProduct a b ≠ 0 := by
  let Q := ∏ b ∈ hf.toFinset, equation b
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b h =>
    equation_ne (hb b (hf.mem_toFinset.mp h))
  obtain ⟨a,ha,he⟩ := dense hw (mul_ne_zero hp hQ)
  rw [map_mul] at he
  have hh := right_ne_zero_of_mul he
  unfold Q at hh
  rw [map_prod] at hh
  refine ⟨a,ha,left_ne_zero_of_mul he,fun b h => ?_⟩
  rw [← equation_eval]
  exact Finset.prod_ne_zero_iff.mp hh b (hf.mem_toFinset.mpr h)

theorem free_cut [Infinite k] [Finite G] (hw : Submodule.span M (W : Set (Vec n M)) = ⊤)
    (hc : Over R c) (h : Curve k R S s) :
    ∃ a ∈ W, Section S a s ∧ ∀ x, Cut S a x → Free R x := by
  obtain ⟨B,hf,hb,he⟩ := h.atlas.exceptions hc
  obtain ⟨p,hp,hs⟩ := h.degree
  obtain ⟨a,ha,hn,hh⟩ := avoid hw hf hb hp
  refine ⟨a,ha,hs _ hn,?_⟩
  rintro x ⟨hx,hx',ht⟩
  by_contra hm
  obtain ⟨b,hb',r,hr,rfl⟩ := he x hx hx' hm
  rw [dotProduct_smul,smul_eq_mul] at ht
  exact mul_ne_zero hr (hh b hb') ht

end CutGen

end Septic.Price
