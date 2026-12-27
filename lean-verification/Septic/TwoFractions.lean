import Septic.FractionOrbit

/-! Записка 44, §7. Совпадение на одной метке даёт одну и ту же
выходную семёрку для обеих дробей. -/
namespace Septic
open Polynomial IntermediateField
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {D : IntermediateField F Ω} [IsGalois F D] {π : A7 ≃* (D ≃ₐ[F] D)}
    {x t : Label → D} {z : Ω}

theorem two_fractions (hπ : PermutesSeven π x) (hx : Function.Injective x)
    (ht : PermutesSeven π t) (hi : Function.Injective t)
    (hz : z ∉ (⊥ : IntermediateField F Ω))
    (h₁ : RationalImage F (x 0 : Ω) z) (h₂ : RationalImage F (t 0 : Ω) z) :
    ∃ (y : Label → Ω) (P Q R S : F[X]), Function.Injective y ∧
        FractionValues P Q (D.val ∘ x) y ∧ FractionValues R S (D.val ∘ t) y ∧
        P.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧ R.natDegree ≤ 2 ∧ S.natDegree ≤ 2 := by
  obtain ⟨y,P,Q,hy,hy',hy₀,hp,hq,hP⟩ := fraction_orbit hπ hx hz h₁
  obtain ⟨y',R,S,hy₂,_,hy'₀,hr,hS,hR⟩ := fraction_orbit ht hi hz h₂
  have he : y' = y := orbit_ext π hy₂ hy 0 (Subtype.ext (hy'₀.trans hy₀.symm))
  subst y'
  exact ⟨D.val ∘ y,P,Q,R,S,D.val.injective.comp hy',hP.map D.val,hR.map D.val,hp,hq,hr,hS⟩

end Septic
