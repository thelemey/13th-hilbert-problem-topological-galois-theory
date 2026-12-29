import Septic.PoleDual
import Septic.AwayPole

/-! Записка 49, §7. Целость следа произведения вне полюса. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}
    {b : Fin n → ℕ} {u : Fin n → M} {z : M} {i : Fin n}

theorem SinglePole.match_pole (hp : SinglePole F v n x) (hn : 0 < n)
    (hu : ∀ j, SinglePole F v (j.val+n*b j) (u j))
    (hg : ∀ j, ∀ l < b j, IsGap F v (j.val+n*l)) {m : ℕ} (ht : SinglePole F v m a) :
    ∃ (j : Fin n) (e : ℕ), SinglePole F v m (x^e*u j) := by
  let j : Fin n := ⟨m%n,Nat.mod_lt _ hn⟩
  have he : j.val + n*(m/n) = m := Nat.mod_add_div _ _
  have hh : b j ≤ m/n := by
    by_contra! h
    have hg' := hg j _ h
    rw [he] at hg'
    exact hg'.2 ⟨a,ht⟩
  let e := m/n - b j
  refine ⟨j,e,mul_ne_zero (pow_ne_zero _ hp.1) (hu j).1,?_,
    ((show Away F v x from hp.2.2).pow e).mul (hu j).2.2⟩
  have hl : m = (j.val + n*b j)+n*e := by
    rw [add_assoc,← Nat.mul_add,show b j+e = m/n from Nat.add_sub_of_le hh,he]
  rw [order_mul _ (pow_ne_zero _ hp.1) (hu j).1,order_power,hp.2.1,(hu j).2.1]
  exact (by push_cast; ring : (e:ℤ)* -(n:ℤ) + -((j.val+n*b j : ℕ):ℤ) =
    -(((j.val+n*b j)+n*e : ℕ):ℤ)).trans (congrArg (fun r : ℕ => -(r:ℤ)) hl.symm)

theorem TracePartner.away [CharZero M] [IsAlgClosed F] (h : CurveField F M)
    (hp : SinglePole F v n x) (hn : 0 < n) (hv : CurvePlace F v)
    (hu : ∀ j, SinglePole F v (j.val+n*b j) (u j))
    (hg : ∀ j, ∀ l < b j, IsGap F v (j.val+n*l)) (hz : TracePartner F⟮x⟯ u i z)
    (ha : Away F v a) : Away F v (localTrace F⟮x⟯ (z*a)) := by
  have hz₀ : Away F v (localTrace F⟮x⟯ (z*0)) := by
    intro w _ _
    simp [localTrace]
  by_cases h0 : a = 0
  · exact h0.symm ▸ hz₀
  obtain ⟨m,hm⟩ := ha.pole h hv h0
  clear h0 ha
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    obtain ⟨j,e,he⟩ := hp.match_pole hn hu hg hm
    obtain ⟨c,hc⟩ := hm.reduce h hv he
    let r := a-algebraMap F M c*(x^e*u j)
    have hr : Away F v (localTrace F⟮x⟯ (z*r)) := by
      rcases hc with h0|⟨l,hl,h'⟩
      · exact (show r = 0 from h0).symm ▸ hz₀
      exact ih l hl h'
    have hm' : algebraMap F M c*x^e ∈ F⟮x⟯ := F⟮x⟯.mul_mem (F⟮x⟯.algebraMap_mem _)
      (_root_.pow_mem (mem_adjoin_simple_self _ _) e)
    have ht : z*a = z*r + (algebraMap F M c*x^e)*(z*u j) := by unfold r; ring
    rw [ht,show ∀ s t, localTrace F⟮x⟯ (s+t) =
      localTrace F⟮x⟯ s + localTrace F⟮x⟯ t from fun _ _ => by simp [localTrace],
      trace_times hm',hz j]
    intro w hw hw'
    apply w.map_add_le (hr w hw hw')
    split
    · rw [mul_one]
      exact ((away_const c).mul ((show Away F v x from hp.2.2).pow e)) w hw hw'
    simp

end Septic
