import Septic.ComplexAttained
import Septic.CriticalFraction

/-! Записка 44, предложение 5 с многочленами над полем подготовки. -/
namespace Septic
open Polynomial IntermediateField
open scoped IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    {a b c : Ω} {x : Label → Ω}

theorem attained_fraction (hi : AlgebraicIndependent ℂ ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg ℂ Ω = 3) :
    let K := orientedBase ℂ a b c x
    let L := septicField ℂ a b c x
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ E ⊓ L = ⊥ ∧
      ∃ (P Q : E[X]) (p q : E) (y : Label → Ω),
        P.natDegree = 2 ∧ Q.natDegree = 2 ∧ IsCoprime P Q ∧ p ≠ q ∧
        derivative P * Q - P * derivative Q = (Polynomial.C (2*(p-q)) : E[X]) *
          ((Polynomial.X : E[X])-Polynomial.C p) * ((Polynomial.X : E[X])-Polynomial.C q) ∧
        FractionValues P Q x y ∧ Function.Injective y ∧ crossRank ℂ y = 2 := by
  intro K L
  obtain ⟨p,q,hf,hl,hn,hd,hy,hr⟩ := complex_attained hi hx ht
  let E := K⟮p,q⟯
  let u : E := ⟨p,mem_adjoin_pair_left K p q⟩
  let v : E := ⟨q,mem_adjoin_pair_right K p q⟩
  have he : u ≠ v := fun h => hn (congrArg Subtype.val h)
  exact ⟨E,hf,hl,criticalFactor u,criticalFactor v,u,v,criticalImage p q x,
    critical_degree u,critical_degree v,critical_coprime he,he,
    critical_determinant u v,critical_values u v hd,hy,hr⟩

end Septic
