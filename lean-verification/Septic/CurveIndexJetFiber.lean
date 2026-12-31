import Septic.CurveIndexJetSystem

/-! Записка 04. §7, лемма 4. Отображение инвариантной системы разделяет орбиты пар. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k J H : Type} [Field k] {w : J} {x y : J → k} {m : ℕ}
open Matrix
variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {p : I → MvPolynomial J k}
variable [Fintype J]
variable {a b : I → k}

def jetValue (f : I → MvPolynomial J k) (x : J → k) (a : I → k) :=
  ∑ i, eval x (f i) * a i

omit [Fintype J] [Fintype G] in
theorem JetInvariant.value (h : JetInvariant π R p) (g : G) (y : J → k) (a : I → k) :
    jetValue p (y ∘ π g) a = jetValue p y (R g *ᵥ a) := by
  have he (j) : eval (y ∘ π g) (p j) = ∑ i, eval y (p i)*R g i j := by
    rw [← eval_rename,h g]
    simp
  simp only [jetValue,he,Matrix.mulVec,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem jet_no_basepoint (R : G →* Matrix I I k)
    (hw : ∀ g, π g w = w) (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (m : ℕ) (ha : a ≠ 0) : ∃ f, JetSystem π R m f ∧ jetValue f x a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨f,hs,he,_⟩ := invariant_jet R hw hx hf m (fun j => if j = i then 1 else 0) 0
  exact ⟨f,hs,by simpa [jetValue,he] using (show a i ≠ 0 from hi)⟩

theorem jet_fiber (hw : ∀ g, π g w = w)
    (hx : x w = 1) (hf : ∀ g, g ≠ 1 → x ≠ x ∘ π g)
    (hy : y w = 1) (hf' : ∀ g, g ≠ 1 → y ≠ y ∘ π g)
    (ha : a ≠ 0) {c : k}
    (h : ∀ f, JetSystem π R m f → jetValue f x a = c * jetValue f y b) :
    ∃ g, x = y ∘ π g ∧ R g *ᵥ a = c • b := by
  have hu : ∃ g, x = y ∘ π g := by
    by_contra! he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨f,hs,h₁,h₂⟩ := separate_orbits R hw hx hf hy he m
      (fun j => if j = i then 1 else 0)
    exact hi (by simpa [jetValue,h₁,h₂] using h f hs)
  obtain ⟨g,rfl⟩ := hu
  refine ⟨g,rfl,?_⟩
  funext i
  obtain ⟨f,hs,he,_⟩ := invariant_jet R hw hy hf' m (fun j => if j = i then 1 else 0) 0
  have hc := h f hs
  rw [hs.1.value g] at hc
  simpa [jetValue,he] using hc

end Septic.CurveIndex
