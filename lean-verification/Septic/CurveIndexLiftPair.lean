import Septic.CurveIndexLiftRange

/-! Записка 04. §2, лемма 3. Снятие множителя по двум согласованным подъёмам. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {x y : G} {d : ℕ}

theorem HasMultiplier.pair [Finite G] [Nontrivial V] (ha : HasMultiplier A c)
    (hm : 0 < m) (hn : 0 < n) (hx : x^m = 1) (hy : y^n = 1) (h : y*x = x^d*y)
    (hi : Function.Injective (liftWord m n x y))
    (hs : Represents A x S) (ht : Represents A y T)
    (hs' : S^m = 1) (ht' : T^n = 1) (he : T*S = S^d*T) :
    MultiplierKilled c (Nat.card G / (m*n)) := by
  have hh : 1 ∈ Set.range (liftWord m n x y) :=
    ⟨(⟨0,hm⟩,⟨0,hn⟩),by simp [liftWord]⟩
  have hu := ha.table hi hh (wordProd d) (liftWord_mul hx hy h) (liftWord_mul hs' ht' he)
    (fun i => ha.rep_mul (ha.rep_pow hs i.1.val) (ha.rep_pow ht i.2.val))
  simpa only [Nat.card_prod,Nat.card_fin] using hu

end Septic.CurveIndex
