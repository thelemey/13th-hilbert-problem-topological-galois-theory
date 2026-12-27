import Septic.ConstantTrace
import Septic.CurveConstants

/-! Записки 41, 42. Центрирование в поле одного корня.
Среднее принадлежит как полю базы, так и устойчивому подполю D. -/
namespace Septic
open Module IntermediateField Polynomial MulAction
open scoped IntermediateField

variable {k F P : Type} [Field k] [Field F] [Field P]
    [Algebra k P] [Algebra F P] [FiniteDimensional F P] [IsGalois F P] [CharZero F]

noncomputable def average (F : Type) [Field F] [Algebra F P] (z : P) :=
  Algebra.trace F P z / (finrank F P : F)

omit [IsGalois F P] in
theorem centered_trace (F : Type) [Field F] [Algebra F P] [FiniteDimensional F P] [CharZero F]
    (z : P) : Algebra.trace F P (z - algebraMap F P (average F z)) = 0 := by
  rw [map_sub,Algebra.trace_algebraMap,nsmul_eq_mul,average,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne'),sub_self]

theorem average_mem (F : Type) [Field F] [Algebra F P] [FiniteDimensional F P]
    [IsGalois F P] (D : IntermediateField k P)
    (hs : ∀ σ : P ≃ₐ[F] P, ∀ z ∈ D, σ z ∈ D) {z : P} (hz : z ∈ D) :
    algebraMap F P (average F z) ∈ D := by
  classical
  rw [average,map_div₀,map_natCast,trace_eq_sum_automorphisms]
  exact D.div_mem (D.sum_mem (fun σ _ => hs σ _ hz)) (D.natCast_mem _)

variable (τ : A7 ≃* (P ≃ₐ[F] P)) {x : Label → P}
    (hτ : ∀ g i, τ g (x i) = x (g • i)) (hx : Function.Injective x)
    (D : IntermediateField k P) (hs : ∀ g : A7, ∀ z ∈ D, τ g z ∈ D)
    (hf : ∀ g : A7, (∀ z ∈ D, τ g z = z) → g = 1)

include hs hf in
theorem centered_stabilizer (i : Label) :
    ∃ z ∈ D, (∀ g ∈ stabilizer A7 i, τ g z = z) ∧ (∃ g, τ g z ≠ z) ∧
      Algebra.trace F P z = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨g,hg⟩ := moveLabel i j
  have hn : g ∉ stabilizer A7 i := fun hm => hj (hg.symm.trans (mem_stabilizer_iff.mp hm))
  obtain ⟨w,hw,hfix,hmove⟩ := subfield_witness τ.toMonoidHom D hs hf (stabilizer A7 i) hn
  have hD (σ : P ≃ₐ[F] P) : ∀ z ∈ D, σ z ∈ D := by
    obtain ⟨a,rfl⟩ := τ.surjective σ
    exact hs a
  refine ⟨_,D.sub_mem hw (average_mem F D hD hw),?_,⟨g,?_⟩,centered_trace F w⟩
  · intro a ha
    rw [map_sub,(τ a).commutes,show τ a w = w from hfix a ha]
  · rw [map_sub,(τ g).commutes]
    exact fun h => hmove (sub_left_inj.mp h)

include hτ hx hs hf in
theorem centered_orbit :
    ∃ (z : F⟮x 0⟯) (y : Label → P), (z : P) = y 0 ∧ Algebra.trace F F⟮x 0⟯ z = 0 ∧
      y 0 ∉ (⊥ : IntermediateField F P) ∧ Function.Injective y ∧
      (∀ i, y i ∈ D) ∧ ∀ g i, τ g (y i) = y (g • i) := by
  obtain ⟨a,ha,hfix,hm,ht⟩ := centered_stabilizer τ D hs hf 0
  obtain ⟨Q,hq,hl,he⟩ := polynomial_of_stabilizer τ hτ hx 0 hfix hm
  let y (i : Label) := aeval (x i) Q
  have hy (g : A7) (i : Label) : τ g (y i) = y (g • i) := by
    unfold y
    rw [← aeval_algHom_apply, hτ]
  have hi := separates (show Realizes F x from fun g => ⟨τ g,hτ g⟩) hx hq hl
  have hz : a ∈ F⟮x 0⟯ := by
    rw [← IsGalois.fixedField_fixingSubgroup F⟮x 0⟯,fixing_simple,mem_fixedField_iff]
    intro σ
    obtain ⟨b,rfl⟩ := τ.surjective σ
    intro hb
    exact hfix b (mem_stabilizer_iff.mpr (hx ((hτ b 0).symm.trans hb)))
  let z : F⟮x 0⟯ := ⟨a,hz⟩
  refine ⟨z,y,he.symm,?_,?_,hi,?_,hy⟩
  · change Algebra.trace F P (z : P) = 0 at ht
    rw [trace_tower_multiplier,nsmul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr finrank_pos.ne')
  · change y 0 = a at he
    rw [he]
    intro hb
    obtain ⟨g,hg⟩ := hm
    obtain ⟨v,rfl⟩ := mem_bot.mp hb
    exact hg ((τ g).commutes v)
  · intro i
    obtain ⟨g,hg⟩ := moveLabel 0 i
    rw [← hg,← hy,show y 0 = a from he]
    exact hs _ _ ha

end Septic
