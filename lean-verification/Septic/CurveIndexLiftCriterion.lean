import Septic.CurveIndexLiftPermutations
import Septic.CurveIndexLiftDetect
import Septic.CurveIndexMultiplierSix

/-! Записка 04. §2, лемма 3. Для A₇ достаточно коммутирования в двух парах. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {A : G → V ≃ₗ[k] V} {c : G → G → kˣ} {h : G} {v : V} {t : kˣ} {m n : ℕ}
variable {S T : V ≃ₗ[k] V} {g : G}
variable {x y : G} {d : ℕ}

theorem liftWord_change (e : G ≃* A7) {a b : A7}
    (hi : Function.Injective (liftWord m n a b)) :
    Function.Injective (liftWord m n (e.symm a) (e.symm b)) := by
  intro i j hh
  apply hi
  simpa only [liftWord,map_mul,map_pow,MulEquiv.apply_symm_apply] using congrArg e hh

theorem HasMultiplier.two_pairs [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (e : G ≃* A7) (ha : HasMultiplier A c)
    (h₂ : Commute (A (e.symm (liftRot^2))) (A (e.symm liftFlip)))
    (h₃ : Commute (A (e.symm liftFirst)) (A (e.symm liftLast))) : Linearizes A := by
  letI : Finite G := Finite.of_injective _ e.injective
  obtain ⟨hf,hr,hc⟩ := flip_relations
  obtain ⟨hs,ht,hu⟩ := triple_relations
  have hh : Nat.card G = 2520 := (Nat.card_congr e.toEquiv).trans order_A7
  rw [map_pow] at h₂
  have hd := ha.dihedral (by rw [← map_pow,hf,map_one]) (by
    rw [← map_mul,← map_pow,hr,map_one]) (by simpa only [map_pow] using hc.map e.symm)
    (liftWord_change e liftRot_inj) h₂
  have he := ha.abelian_pair (by decide : 0 < 3) (by decide : 0 < 3)
    (by rw [← map_pow,hs,map_one]) (by rw [← map_pow,ht,map_one]) (hu.map e.symm)
    (liftWord_change e liftTriple_inj) h₃
  rw [hh] at hd he
  exact ha.lift (((ha.six e).gcd hd).gcd he)

end Septic.CurveIndex
