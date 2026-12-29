import Septic.RestrictGalois
import Septic.TensorPair

/-! Записка 52. Непостоянная неподвижная функция и конечная устойчивая система образующих. -/
namespace Septic.Ninety
open IntermediateField
open scoped Classical
variable {k P G : Type} [Field k] [Field P] [Algebra k P] [Group G]
    {τ : G →* (P ≃ₐ[k] P)}

theorem fixed_parameter [IsAlgClosed k] [Finite G] [Nontrivial G] (hi : Function.Injective τ) :
    ∃ q : P, Transcendental k q ∧ ∀ g, τ g q = q := by
  let D := fixedField τ.range
  letI : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  letI : FiniteDimensional D P :=
    inferInstanceAs (FiniteDimensional (FixedPoints.subfield τ.range P) P)
  have ht : Algebra.Transcendental k D := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    obtain ⟨g,hg⟩ := exists_ne (1:G)
    apply hg
    apply hi
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ algebraicClosure k P :=
      mem_algebraicClosure_iff.mpr ((IsIntegral.of_finite D x).trans_isAlgebraic k)
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k P)] at hx
    obtain ⟨a,rfl⟩ := mem_bot.mp hx
    rw [(τ g).commutes,(τ 1).commutes]
  obtain ⟨a,ha⟩ := Algebra.Transcendental.transcendental (R:=k) (A:=D)
  refine ⟨a.val,?_,fun g => (mem_fixedField_iff _ _).mp a.property (τ g) ⟨g,rfl⟩⟩
  exact fun h => ha ((isAlgebraic_algebraMap_iff (algebraMap D P).injective).mp h)

theorem stable_generators [Finite G] (τ : G →* (P ≃ₐ[k] P))
    (hf : (⊤ : IntermediateField k P).FG) (q : P) :
    ∃ S : Set P, S.Finite ∧ q ∈ S ∧ adjoin k S = ⊤ ∧ ∀ g, ∀ x ∈ S, τ g x ∈ S := by
  obtain ⟨s,hs,he⟩ := fg_def.mp hf
  let S := ⋃ g : G, τ g '' insert q s
  have hh : insert q s ⊆ S := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨1,a,ha,by rw [map_one]; rfl⟩
  refine ⟨S,Set.finite_iUnion (fun g => (hs.insert q).image (τ g)),
    hh (Set.mem_insert _ _),?_,?_⟩
  · exact top_le_iff.mp (he ▸ adjoin.mono k s S ((Set.subset_insert q s).trans hh))
  · intro g x hx
    obtain ⟨h,a,ha,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨g*h,a,ha,by rw [map_mul]; rfl⟩

end Septic.Ninety
