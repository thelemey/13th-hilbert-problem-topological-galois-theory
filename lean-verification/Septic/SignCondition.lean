import Septic.RootSlots

/-! Записка 48. Условия (1) и проверка на любом ненулевом
образующем U. Обратная импликация работает и без специальной
формы рациональной функции от корня. -/
namespace Septic
open Module IntermediateField
open scoped IntermediateField

def InvolutionForm (k E : Type) [Field k] [Field E] [Algebra k E]
    {A : Type} [Field A] [Algebra E A] (x z : A) : Prop :=
  ∃ a b c e d : E, a*e-b*c ≠ 0 ∧ d ∉ Set.range (algebraMap k E) ∧
    let j := algebraMap E A
    let y := fractional (j a) (j b) (j c) (j e) x
    j c*x+j e ≠ 0 ∧ 1-j d*y^2 ≠ 0 ∧ z = (1-y^2)/(1-j d*y^2)

def SignCondition (k : Type) [Field k] {E A M : Type} [Field E] [Field A] [Field M]
    [Algebra k E] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [Algebra E M] [Algebra k M] [CharZero E] [Algebra.IsAlgebraic E A]
    (σ : Label ↪ (A →ₐ[E] M)) (z : A) : Prop :=
  z ≠ 0 ∧ Function.Injective (slots σ z) ∧ crossRank k (slots σ z) = 3 ∧
  elementW k E z ⊔ timesSpan z (elementW k E z) = ⊤ ∧
  ∀ h ∈ elementU k E z, h ≠ 0 → ∃ a : E, algebraMap E A a = h^2/z

variable {k E M : Type} [Field k] [Field E] [Field M] [CharZero E] [CharZero M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M] [IsGalois E M]
    {x : Label → M} (π : A7 ≃* (M ≃ₐ[E] M))

def SignWitness (k E : Type) [Field k] [Field E] [Algebra k E] [CharZero E]
    [Algebra E M] [Algebra k M] [IsScalarTower k E M] [IsGalois E M] (x : Label → M) :=
  ∃ (σ : Label ↪ (E⟮x 0⟯ →ₐ[E] M)) (z : E⟮x 0⟯),
    slots σ (rootAt E (x 0)) = x ∧ InvolutionForm k E (rootAt E (x 0)) z ∧ SignCondition k σ z

theorem sign_compression (hp : PermutesSeven π x) (hi : Function.Injective x)
    (ht : Algebra.trdeg k E = 3) {i : Label} (σ : Label ↪ (E⟮x i⟯ →ₐ[E] M))
    (he : slots σ (rootAt E (x i)) = x) {z : E⟮x i⟯} (h : SignCondition k σ z) :
    ∃ y : Label → M, PermutesSeven π y ∧ Function.Injective y ∧ crossRank k y = 1 := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have hd := degree_seven π hp hi i
  obtain ⟨hz,hj,hr,hw,hh⟩ := h
  have hu := (element_dimensions σ hd hz ht hj hr).2.mpr hw
  haveI : Nontrivial (elementU k E z) := Module.nontrivial_of_finrank_pos
    (show 0 < finrank E (elementU k E z) by rw [hu]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : elementU k E z)
  have hn : (v : E⟮x i⟯) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨a,ha⟩ := hh _ v.property hn
  have h1 := rank_one_of_element σ hd hz ht hj hr v.property hn ⟨a,ha⟩
  refine ⟨_,slots_permute π hp σ he v,?_,h1⟩
  have ha' : a ≠ 0 := by
    intro he'
    apply div_ne_zero (pow_ne_zero 2 hn) hz
    rw [← ha,he',map_zero]
  have hs := (map_ne_zero_iff _ (algebraMap E M).injective).mpr ha'
  have hf (l) : slots σ v l ^ 2 = algebraMap E M a * slots σ z l := by
    rw [slots,slots,← map_pow,← (σ l).commutes,← map_mul,ha,div_mul_cancel₀ _ hz]
  intro j l he'
  apply hj
  apply mul_left_cancel₀ hs
  rw [← hf,← hf,he']

end Septic
