import Septic.QuarticMotionFiniteStage
import Septic.QuarticMotionRationalSplitting
import Septic.QuarticMotionTheoremSevenFull

/-! Записка 62. §9. Доминирование поверхности выхода при расщеплении хотя бы над одним семейством столкновений. -/
namespace Septic.QuarticMotion
open IntermediateField Module Motions
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {E : IntermediateField k M}
    {a b z u v w : M} {x : Label → M}
open Finset
variable {i j : Label} [CharZero k] [CharZero M] [IsAlgClosed k]

def SplitsAtPair (L : IntermediateField k M) (x : Label → M) (i j : Label) : Prop :=
  ∀ (t : Label → k), t i = t j → (univ.image t).card = 4 →
    ∀ (V : ValuationSubring M) (m : Label), Exceptional V x t m → RationalSplitting k L V

set_option maxHeartbeats 1000000 in
theorem Setting.plane_dominates (s : Setting E a b z x) (hu : u ∈ E) (hv : v ∈ E) (hw : w ∈ E)
    (hr : affRank k (values x (quartic u v w)) 0 1 ≤ 2) (hi : i ≠ j)
    (hs : SplitsAtPair ((septicField k a b z x).restrictScalars k) x i j) :
    Algebra.trdeg k (outputField k x u v w) = 2 ∧
      Nonempty (outputField k x u v w →ₐ[k] RationalPlane k) := by
  constructor
  · have hh := (s.rank_two hu hv hw hr).1
    unfold affRank at hh
    unfold outputField
    rw [← cast_rank,hh,Nat.cast_ofNat]
  obtain ⟨V,r,t,p,he,hl,σ,m,n,l,hx,_,_⟩ := s.theorem_seven_full hu hv hw hr hi
  let L := (septicField k a b z x).restrictScalars k
  letI : Algebra k (Resid V) := r.toAlgebra
  letI : FiniteDimensional L M := s.finite_stage
  have ht := hl.four
  rw [← image_image,card_image_of_injective _ r.injective] at ht
  obtain ⟨f⟩ := (hs t he ht V m hx).residue hl.base
  exact ⟨f.comp σ⟩

end Septic.QuarticMotion
