import Septic.PriceCutGenAvoid

/-! Записка 58. §3. Разделение одной точки сечения отношением двух форм. -/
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

def value (a b x : Vec n M) := dotProduct a x / dotProduct b x

theorem Ray.value_eq (h : Ray x y) (a b : Vec n M) : value a b x = value a b y := by
  obtain ⟨r,hr,rfl⟩ := h
  rw [value,value,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ hr]

def difference (b x y : Vec n M) := dotProduct b y • x - dotProduct b x • y

theorem ratio_difference (hb : dotProduct b x ≠ 0) (hy : dotProduct b y ≠ 0)
    (he : value a b x = value a b y) : dotProduct a (difference b x y) = 0 := by
  rw [difference,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,sub_eq_zero,mul_comm (dotProduct b y),mul_comm (dotProduct b x)]
  exact (div_eq_div_iff hb hy).mp he

theorem difference_ray (hb : dotProduct b x ≠ 0) (hy : dotProduct b y ≠ 0)
    (he : difference b x y = 0) : Ray x y := by
  have hh : dotProduct b y • x = dotProduct b x • y := sub_eq_zero.mp he
  exact ⟨(dotProduct b x)⁻¹ * dotProduct b y,mul_ne_zero (inv_ne_zero hb) hy,
    by rw [mul_smul,hh,inv_smul_smul₀ hb]⟩

theorem project [Infinite k] {W : Submodule k (Vec n M)}
    (hw : Submodule.span M (W : Set (Vec n M)) = ⊤)
    (hb : dotProduct b x ≠ 0) (t : Fin s → Vec n M) :
    ∃ a ∈ W, ∀ i, dotProduct b (t i) ≠ 0 → value a b x = value a b (t i) → Ray x (t i) := by
  let B := Set.range (fun i => difference b x (t i)) \ {0}
  have hf : B.Finite := (Set.finite_range _).diff _
  have hn : ∀ v ∈ B, v ≠ 0 := fun _ h => h.2
  obtain ⟨a,ha,_,he⟩ := avoid hw hf hn (p:=1) one_ne_zero
  refine ⟨a,ha,?_⟩
  intro i hi hh
  apply difference_ray hb hi
  by_contra h
  exact he _ ⟨Set.mem_range_self i,h⟩ (ratio_difference hb hi hh)

end CutGen

end Septic.Price
