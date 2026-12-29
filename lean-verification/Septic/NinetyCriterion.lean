import Septic.NinetyOneRoot
import Septic.NinetyReach
import Septic.NinetySeptic

/-! Записка 52. Критерий §8 без производных для любого из двух заранее фиксированных λ и любой метки. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {z : Ω}
    {l : k} {a b c : Ω}

theorem Reached.test [IsGalois K L] (h : Reached L E x l)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x) (i : Label) : Test L (x i) l := by
  obtain ⟨F,w,t,_,s,_,_,hc,ha,m,_⟩ := h
  letI := stage_galois L s.tower.le
  obtain ⟨π,hπ⟩ := stage_action ρ X hp s.tower.le s.inter
  have hw : labelField k w ≤ (stageField L F).restrictScalars k := by
    rw [stageField_eq]
    exact hc.inside
  exact ⟨F,s.tower,s.inter,w i,one_root π (X:=stageValue L F ∘ X) hπ hX hi ha hw m i⟩

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]

theorem criterion [Algebra ℚ k] [IsGalois K L] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3) (i : Label) :
    SolvableByTower K L ↔ Test L (x i) l := by
  constructor
  · rintro ⟨B,hB,hL⟩
    have hu : Function.Injective X := by
      intro a b h
      apply hi
      rw [← hX,← hX,h]
    obtain ⟨E,t,hi',hd⟩ := first_stage_drop (L:=L) hB (X i).property
      (label_outside ρ X hp hu i) (hL (X i).property)
    exact (reach hk hl ρ X hp hX hi hf ht ⟨t,hi'⟩ hd).test ρ X hp hX hi i
  · rw [← hX]
    exact Test.solve ρ X hp

variable [CharZero Ω]

theorem septic_criterion [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (i : Label) :
    SolvableByTower (orientedBase k a b c x) (septicField k a b c x) ↔
      Test (septicField k a b c x) (x i) l := by
  obtain ⟨_,_,ρ,hρ⟩ := septic_group hi hx ht
  exact criterion hk hl ρ _ hρ (fun _ => rfl) hx.inj
    (oriented_fg k a b c x) (oriented_trdeg hi ht x) i

theorem complex_criterion [Algebra ℂ Ω] {l₀ : ℂ} (hl : Parameter l₀)
    (hi : AlgebraicIndependent ℂ ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg ℂ Ω = 3) (i : Label) :
    SolvableByTower (orientedBase ℂ a b c x) (septicField ℂ a b c x) ↔
      Test (septicField ℂ a b c x) (x i) l₀ :=
  septic_criterion enough_complex_constants hl hi hx ht i

end Septic.Ninety
