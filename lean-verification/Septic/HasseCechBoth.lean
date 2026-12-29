import Septic.HasseCechTwist
import Septic.HasseCechTwistedSum
import Septic.HasseCechInvariantClasses

/-! Записка 55. §3. Вложения двух слагаемых и описание суммы как всех A₇-инвариантов. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open scoped Charts
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

variable [IsAlgClosed k]

abbrev PairH (k : Type) [Field k] := H1 k false × H1 k true

noncomputable def both : PairH k →ₗ[k] (vectors k t false).Coh :=
  Symmetry.combine (dualCoh k t) (inclusion m σ hσ false) (inclusion m σ hσ true)

theorem both_add (x : PairH k) :
    both m σ hσ x = inclusion m σ hσ false x.1 + dualCoh k t (inclusion m σ hσ true x.2) := rfl

theorem both_injective : Function.Injective (both m σ hσ) :=
  (sym m σ hσ false).combined_injective (sym m σ hσ true) (dualCoh k t) (dual_action σ)
    (inclusion m σ hσ false) (inclusion m σ hσ true)
    (incl_range m σ hσ) (incl_range m σ hσ) (incl_injective m σ hσ _) (incl_injective m σ hσ _)

theorem both_range (y : (vectors k t false).Coh) :
    y ∈ LinearMap.range (both m σ hσ) ↔ (sym m σ hσ false).even y :=
  (sym m σ hσ false).combined_range (sym m σ hσ true) (dualCoh k t) (dual_action σ)
    (inclusion m σ hσ false) (inclusion m σ hσ true)
    (incl_range m σ hσ) (incl_range m σ hσ) y

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
noncomputable def pairFrob (k : Type) [Field k] [CharP k 17] :
    PairH k →ₛₗ[frobenius k 17] PairH k where
  toFun x := (inducedFrob k false x.1,inducedFrob k true x.2)
  map_add' x y := Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
  map_smul' c x := Prod.ext (map_smulₛₗ _ c x.1) (map_smulₛₗ _ c x.2)

theorem both_phi (x : PairH k) :
    both m σ hσ (pairFrob k x) = (phi_respects k t false).coh (both m σ hσ x) := by
  rw [both_add,both_add,map_add]
  change inclusion m σ hσ false (inducedFrob k false x.1) +
    dualCoh k t (inclusion m σ hσ true (inducedFrob k true x.2)) = _
  rw [incl_phi,incl_phi,dual_phi]


end Cech

end Septic.HasseWitt
