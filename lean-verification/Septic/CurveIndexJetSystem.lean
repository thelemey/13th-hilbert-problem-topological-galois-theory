import Septic.CurveIndexJetOrbit

/-! Записка 04. §7, лемма 4. Единая степень для интерполяции первых струй и разделения двух орбит. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}
variable [Fintype J]
variable {a b : I → k}

noncomputable def jetDegree (G : Type) [Group G] [Fintype G] (m : ℕ) :=
  (Fintype.card {g : G // g ≠ 1} + Fintype.card G)*2 + m + 1

def JetSystem (π : G →* Equiv.Perm J) (R : G →* Matrix I I k)
    (m : ℕ) (f : I → MvPolynomial J k) : Prop :=
  JetInvariant π R f ∧ ∀ j, (f j).IsHomogeneous (jetDegree G m)

theorem invariant_jet (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (m : ℕ) (a : I → k) (v : I → J → k) :
    ∃ f : I → MvPolynomial J k, JetSystem π R m f ∧
      (∀ j, eval x (f j) = a j) ∧ ∀ j b, b ≠ w → eval x (pderiv b (f j)) = v j b := by
  let z : Empty → J → k := fun i => nomatch i
  obtain ⟨f,hi,hd,ha,hv,_⟩ := jet_orbit R hw hx hf (z:=z)
    (fun i => nomatch i) (fun i => nomatch i) (Fintype.card G*2 + m) a v
  refine ⟨f,⟨hi,fun j => ?_⟩,ha,hv⟩
  simpa only [jetDegree,Fintype.card_sum,Fintype.card_empty,add_zero,add_mul,add_assoc] using hd j

theorem separate_orbits (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (hy : y w = 1) (he : ∀ g, x ≠ y ∘ π g) (m : ℕ) (a : I → k) :
    ∃ f : I → MvPolynomial J k, JetSystem π R m f ∧
      (∀ j, eval x (f j) = a j) ∧ ∀ j, eval y (f j) = 0 := by
  obtain ⟨f,hi,hd,ha,_,hz⟩ := jet_orbit R hw hx hf
    (z:=fun g => y ∘ π g) (fun g => by simp [hw,hy]) he m a 0
  refine ⟨f,⟨hi,fun j => ?_⟩,ha,hz y (fun g => ⟨g,rfl⟩)⟩
  simpa only [jetDegree,Fintype.card_sum] using hd j

end Septic.CurveIndex
