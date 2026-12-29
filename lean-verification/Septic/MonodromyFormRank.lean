import Septic.MonodromyGeometry
import Septic.MonodromyComparison

/-! Записка 53. §§4 и 9. Удвоенный ранг как функция двух вложений и его сравнение с рангом действия. -/
namespace Septic.Monodromy
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Derivation k M M}
    {X : Type} [Field X] [Algebra k X] {u v : M →ₐ[k] X} {a b s : M}
open KaehlerDifferential
open scoped KaehlerDifferential
variable {t : M}
variable {E : IntermediateField k M}
    {z : E}
variable {δ : Derivation k E E}
variable {W : Submodule k (regularSpace d)}

noncomputable def twiceRank (u v : M →ₐ[k] X) (π : A7 ≃* (M ≃ₐ[E] M))
    (d : Derivation k M M) (z : E) :=
  2 * finrank k (LinearMap.range (difference u v z.val (nt π d)))

variable [CharZero k] [CharZero M] [CharZero X] [IsAlgClosed k] [IsGalois E M]
    (π : A7 ≃* (M ≃ₐ[E] M)) (h : CurveField k M) (ha : Adapted d δ z)
include π h ha

theorem twiceRank_closure (hn : closedImage u ≠ closedImage v) : 272 ≤ twiceRank u v π d z :=
  Nat.mul_le_mul_left 2 (moved_rank π h ha hn).2

theorem twiceRank_move (hp : Compatible π u v) (hn : u ≠ v) {n : ℕ}
    (ht : n ≤ 270 ∨ (n ≤ 272 ∧ gapGenus k M < 271)) : n ≤ twiceRank u v π d z := by
  obtain ⟨hl,hu,_⟩ := unequal_rank π h ha hp hn
  exact ht.elim (fun h₀ => h₀.trans hl) (fun h₀ => h₀.1.trans (hu h₀.2))

def HasComparison {H V : Type} [Group H] [AddCommGroup V] [Module k V]
    (T : H →* (V ≃ₗ[k] V)) (g : H) (u v : M →ₐ[k] X)
    (π : A7 ≃* (M ≃ₐ[E] M)) (d : Derivation k M M) (z : E) : Prop :=
  Nonempty (Comparison T g ((forms d u z.val).domRestrict (nt π d))
        ((forms d v z.val).domRestrict (nt π d)))

omit [CharZero k] [CharZero X] [IsGalois E M] in
theorem twiceRank_le {H V : Type} [Group H] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {T : H →* (V ≃ₗ[k] V)} {g : H}
    (hc : HasComparison T g u v π d z) :
    twiceRank u v π d z ≤ defect T g := by
  letI := (h.regular_dimension ha.ne).1
  obtain ⟨c⟩ := hc
  exact c.bound

end Septic.Monodromy
