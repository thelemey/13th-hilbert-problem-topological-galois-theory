import Septic.NinetyLabelSection
import Septic.NinetySmallAction
import Septic.NinetyExistence

/-! Записка 52. Существование поля сечения степени 90 для произвольного точного действия A₇. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] [IsScalarTower k P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {l : k} {y : N} {w : Label → N}

theorem general_section [IsAlgClosed k] [CharZero k] [CharZero P] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (l : k) (s : N) (z : Label → N),
      LabelSection τ l s z := by
  obtain ⟨F,_,_,_,_,_,u,B,σ,q,hu,hb,hP,hσ,he,hq,hq'⟩ := small_action hk hf hi
  letI : CharZero F := ⟨by
    intro m n h
    have hh := congrArg (algebraMap F k) h
    simpa only [map_natCast,Nat.cast_inj] using hh⟩
  obtain ⟨l,M,s,z,_,m,_,_,_,ρ,hρ⟩ := example_field F
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  obtain ⟨T,_,_,_,_,r,y,w,hw,hin,hy,hr,hd,ha⟩ :=
    product_labels m hσ ρ.toMonoidHom (fun g i => g • i) hρ
  letI : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  have hc (g : A7) (a : B) : τ g (algebraMap B P a) = algebraMap B P (σ g a) := (he g a).symm
  obtain ⟨N,t,v,h⟩ := specialize_labels hu hb hP hc hq hq' m.parameter hw hin hy hr hd ha
  exact ⟨N,_,t,v,h⟩

end Septic.Ninety
