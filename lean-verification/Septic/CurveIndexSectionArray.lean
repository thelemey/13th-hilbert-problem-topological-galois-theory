import Septic.CurveIndexTripleModel
import Septic.CurveIndexOnly356

/-! Записка 04. §6. Массив рациональных функций с ограниченными полюсами на данной кривой. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {τ : A7 →* (D ≃ₐ[k] D)} {F : IntermediateField k D}
    {f : Valuation D ℤᵐ⁰ → ℤ} {m : ℕ} {a z : D} {w : Point k D}
    {c : Array3 D}

structure SectionArray (τ : A7 →* (D ≃ₐ[k] D)) (f : Valuation D ℤᵐ⁰ → ℤ)
    (c : Array3 D) : Prop extends SignedArray c where
  sum_zero : ∀ j l, ∑ i, c i j l = 0
  equivariant : ∀ (g : A7) i j l, τ g (c i j l) = c (g.val i) (g.val j) (g.val l)
  nonzero : c 4 5 6 ≠ 0
  section_mem : ∀ i j l, c i j l ∈ divisorSpace k f

theorem section_array (hf : Preserved τ f) (e : A7 ≃* A7)
    {b : Array3 (divisorSpace k f)}
    (hb : Model ((seriesAction hf).comp e.toMonoidHom) b) :
    SectionArray (τ.comp e.toMonoidHom) f (fun i j l => (b i j l).val) := by
  refine ⟨⟨fun i j l hn => congrArg Subtype.val (hb.repeats i j l hn),
    fun i j l => congrArg Subtype.val (hb.swap12 i j l),
    fun i j l => congrArg Subtype.val (hb.swap23 i j l)⟩,?_,
    fun g i j l => congrArg Subtype.val (hb.equivariant g i j l),
    fun hh => hb.nonzero (Subtype.ext hh),fun i j l => (b i j l).property⟩
  intro j l
  have hh := congrArg (divisorSpace k f).subtype (hb.sum_zero j l)
  rw [map_sum,map_zero] at hh
  exact hh

theorem has_array [CharZero k] [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hi : Function.Injective τ) (hd : Degree k f 84)
    (hf : Preserved τ f) [FiniteDimensional k (divisorSpace k f)]
    (hn : finrank k (divisorSpace k f) = 10) :
    ∃ (e : A7 ≃* A7) (c : Array3 D), SectionArray (τ.comp e.toMonoidHom) f c := by
  letI : Nontrivial (divisorSpace k f) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank k (divisorSpace k f) by omega)
  rcases alternative (seriesAction hf) (by omega) with ⟨ι,v,hι,hv,hv'⟩ | ⟨x,hx,he⟩
  · have hJ : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup,Nat.card_fin];decide
    exact (signed_line ι hι order_A7 hJ seven_orders six_orders h hi (by decide : 0 < 84)
      (by decide) hd hf hv hv').elim
  obtain ⟨e,b,hb⟩ := triple_model _ hx he
  exact ⟨e,_,section_array hf e hb⟩

end Septic.CurveIndex
