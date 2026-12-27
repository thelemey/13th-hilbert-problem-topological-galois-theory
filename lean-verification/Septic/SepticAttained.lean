import Septic.AttainedTwo
import Septic.SmallConstants

/-! Записка 44, предложение 5 над любым алгебраически замкнутым
полем констант характеристики нуль со степенью трансцендентности
не менее четырёх над рациональными числами. -/
namespace Septic
open IntermediateField
open scoped IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [Algebra ℚ k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {a b c : Ω} {x : Label → Ω}

theorem septic_attained (hk : 4 ≤ Algebra.trdeg ℚ k)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : AttainedTwo k a b c x := by
  obtain ⟨F,_,_,_,v,hv⟩ := small_constants hk
  letI : Algebra F Ω := ((algebraMap k Ω).comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact attained_over_four hv hi hx ht

end Septic
