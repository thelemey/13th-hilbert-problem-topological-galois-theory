import Septic.WildModel
import Septic.HasseEvenTest
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! Записка 56. §4. Вложение текущего поля в неподвижное и спуск степени шага. -/
namespace Septic.Wild
open Finset Module Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω C M N : Type} [Field K] [Field Ω] [Field C] [Field M] [Field N]
    [Algebra K Ω] [Algebra C M] [Algebra C N]
    {j : M →+* Ω} {σ : A7 →* (M ≃ₐ[C] M)} {E : IntermediateField K Ω}
    {a b c y l : Ω} {x : Label → Ω} {S : Set Ω}

def Inside (j : M →+* Ω) (σ : A7 →* (M ≃ₐ[C] M)) (E : IntermediateField K Ω) : Prop :=
  ∀ a ∈ E, ∃ d : fixedField σ.range, j d.val = a

variable (h : Inside j σ E)
include h

theorem Inside.lift {d : M} (hd : j d ∈ E) (g : A7) : σ g d = d := by
  obtain ⟨r,hr⟩ := h _ hd
  rw [← j.injective hr]
  exact (mem_fixedField_iff _ _).mp r.property (σ g) ⟨g,rfl⟩

theorem Inside.degree {d : M} (hd : j d ∈ E) (hi : Irreducible (stepPoly d))
    (hy : y^17-y = j d) : extensionDegree E (enlarge E y) = 17 := by
  choose q hq using fun a : E => h a.val a.property
  let f : E →+* M :=
    { toFun := fun a => (q a).val
      map_zero' := j.injective (by rw [hq,map_zero];rfl)
      map_one' := j.injective (by rw [hq,map_one];rfl)
      map_add' := fun a b => j.injective (by rw [map_add,hq,hq,hq];rfl)
      map_mul' := fun a b => j.injective (by rw [map_mul,hq,hq,hq];rfl) }
  let u : E := ⟨j d,hd⟩
  have he : f u = d := j.injective (hq u)
  have hu : Irreducible (stepPoly u) := by
    apply Monic.irreducible_of_irreducible_map f _ (step_monic u)
    rwa [step_map,he]
  have hz : y^17-y = algebraMap E Ω u := hy
  rw [enlarge,degree_restrict,adjoin.finrank (step_integral hz),
    ← minpoly.eq_of_irreducible_of_monic hu ((step_eval _ _).mpr hz) (step_monic _),step_degree]

theorem Inside.next [Algebra M N] {i : N →+* Ω} {β : A7 →* (N ≃ₐ[C] N)}
    (he : ∀ a, i (algebraMap M N a) = j a)
    (ht : ∀ g a, β g (algebraMap M N a) = algebraMap M N (σ g a))
    {w : N} (hw : ∀ g, β g w = w) : Inside i β (enlarge E (i w)) := by
  intro u hu
  change u ∈ E⟮i w⟯ at hu
  refine adjoin_induction E (p:=fun a _ => ∃ r : fixedField β.range, i r.val = a)
    ?_ ?_ ?_ ?_ ?_ hu
  · rintro a (rfl : a = i w)
    refine ⟨⟨w,(mem_fixedField_iff _ _).mpr ?_⟩,rfl⟩
    rintro _ ⟨g,rfl⟩
    exact hw g
  · intro a
    obtain ⟨d,hd⟩ := h _ a.property
    refine ⟨⟨algebraMap M N d.val,(mem_fixedField_iff _ _).mpr ?_⟩,(he _).trans hd⟩
    rintro _ ⟨g,rfl⟩
    rw [ht,(mem_fixedField_iff _ _).mp d.property (σ g) ⟨g,rfl⟩]
  · rintro _ _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,map_add i _ _⟩
  · rintro _ _ ⟨p,rfl⟩
    exact ⟨p⁻¹,map_inv₀ i _⟩
  · rintro _ _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p*q,map_mul i _ _⟩

end Septic.Wild
