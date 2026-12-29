import Septic.NinetyLabelSection
import Septic.NinetySmallAction
import Septic.NinetyExistence

/-! Записка 52. Сечение с заранее указанным корнем квадратного уравнения для λ. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k P N : Type} [Field k] [Field P] [Field N] [Algebra k P] [Algebra k N]
    [Algebra P N] [IsScalarTower k P N] {τ : A7 →* (P ≃ₐ[k] P)}
    {l : k} {y : N} {w : Label → N}

theorem Parameter.descend (F : Type) [Field F] [CharZero F] [IsAlgClosed F] [Algebra F k]
    (hl : Parameter l) : ∃ c : F, Parameter c ∧ algebraMap F k c = l := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (21:F) (by decide : 0 < 2)
  have he : (l - algebraMap F k ((3+2*x)/9)) * (l - algebraMap F k ((3+2*(-x))/9)) = 0 := by
    have hu := congrArg (algebraMap F k) hx
    simp only [map_div₀,map_add,map_ofNat,map_mul,map_neg,map_pow] at hu ⊢
    letI : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
    unfold Parameter at hl
    linear_combination (1/27)*hl - (4/81)*hu
  rcases mul_eq_zero.mp he with h|h
  · exact ⟨_,choose_parameter hx,(sub_eq_zero.mp h).symm⟩
  · exact ⟨_,choose_parameter (show (-x)^2 = 21 by rw [neg_sq,hx]),(sub_eq_zero.mp h).symm⟩

theorem chosen_section [IsAlgClosed k] [CharZero k] [CharZero P] [Algebra ℚ k]
    (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    (hl : Parameter l) (hf : (⊤ : IntermediateField k P).FG) (hi : Function.Injective τ) :
    ∃ (N : IntermediateField P (AlgebraicClosure P)) (s : N) (z : Label → N),
      LabelSection τ l s z := by
  obtain ⟨F,_,_,_,_,_,u,B,σ,q,hu,hb,hP,hσ,he,hq,hq'⟩ := small_action hk hf hi
  letI : CharZero F := ⟨by
    intro m n h
    have hh := congrArg (algebraMap F k) h
    simpa only [map_natCast,Nat.cast_inj] using hh⟩
  obtain ⟨c,hc,rfl⟩ := hl.descend F
  obtain ⟨M,s,z,_,m⟩ := exists_model hc
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  obtain ⟨_,_,_,ρ,hρ⟩ := m.properties
  obtain ⟨T,_,_,_,_,r,y,w,hw,hin,hy,hr,hd,ha⟩ :=
    product_labels m hσ ρ.toMonoidHom (fun g i => g • i) hρ
  letI : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  have hc (g : A7) (a : B) : τ g (algebraMap B P a) = algebraMap B P (σ g a) := (he g a).symm
  obtain ⟨N,t,v,h⟩ := specialize_labels hu hb hP hc hq hq' m.parameter hw hin hy hr hd ha
  exact ⟨N,t,v,h⟩

end Septic.Ninety
