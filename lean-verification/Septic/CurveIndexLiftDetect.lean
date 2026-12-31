import Septic.CurveIndexLiftPair
import Septic.CurveIndexLiftReflection
import Septic.CurveIndexLiftRotation

/-! Записка 04. §2, лемма 3. Снятие двух первичных частей множителя проверкой коммутаторов. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {x y : G} {d : ℕ}

variable [Finite G] [Nontrivial V] [IsAlgClosed k]

theorem HasMultiplier.abelian_pair (ha : HasMultiplier A c)
    (hm : 0 < m) (hn : 0 < n) (hx : x^m = 1) (hy : y^n = 1) (h : Commute x y)
    (hi : Function.Injective (liftWord m n x y)) (hc : Commute (A x) (A y)) :
    MultiplierKilled c (Nat.card G / (m*n)) := by
  obtain ⟨S,hs,hs'⟩ := ha.normalize hm hx
  obtain ⟨T,ht,ht'⟩ := ha.normalize hn hy
  exact ha.pair (d:=1) hm hn hx hy (by rw [pow_one,h.eq]) hi hs ht hs' ht'
    (by rw [pow_one,(hs.swap ht hc).eq])

theorem HasMultiplier.dihedral (ha : HasMultiplier A c)
    (hy : y^2 = 1) (h : (y*x)^2 = 1) (hw : Commute (x^2) y)
    (hi : Function.Injective (liftWord 4 2 x y)) (hc : Commute (A (x^2)) (A y)) :
    MultiplierKilled c (Nat.card G / 8) := by
  obtain ⟨T,ht,ht'⟩ := ha.normalize (by decide : 0 < 2) hy
  obtain ⟨S,hs,hh⟩ := ha.reflection ht h
  obtain ⟨hx,he⟩ := rotation_relations hy h hw
  obtain ⟨hs',he'⟩ := rotation_relations ht' hh ((ha.rep_pow hs 2).swap ht hc)
  exact ha.pair (by decide) (by decide) hx hy he hi hs ht hs' ht' he'

end Septic.CurveIndex
