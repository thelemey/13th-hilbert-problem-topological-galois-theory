import Septic.SevenCharacters

/-! Записка 38, §§5–6. Численная часть следствия 3 и случай равенства.
Входной список длин циклов может содержать повторы и неподвижные точки. -/
namespace Septic.Sheets

def activeCycles (m : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => if m ∣ d then activeCycles m ds + 1 else activeCycles m ds

theorem cycle_bound (m : Nat) (ds : List Nat) (hpos : ∀ d ∈ ds, 0 < d) :
    m * activeCycles m ds ≤ ds.sum ∧
    (m * activeCycles m ds = ds.sum → ds = List.replicate (activeCycles m ds) m) := by
  induction ds with
  | nil => simp [activeCycles]
  | cons d ds ih =>
    have hd := hpos d (by simp)
    obtain ⟨hl,he⟩ := ih (fun x hx => hpos x (by simp [hx]))
    rw [activeCycles,List.sum_cons]
    split
    · rename_i h
      rw [Nat.mul_succ]
      have := Nat.le_of_dvd hd h
      refine ⟨by omega,fun heq => ?_⟩
      rw [List.replicate_succ]
      have hx : d = m := by omega
      rw [hx]
      exact congrArg (List.cons m) (he (by omega))
    exact ⟨by omega,by omega⟩

theorem min_dimension {v : Nat} (hv : v ∈ SevenCharacters.dims.drop 1) : 6 ≤ v := by
  simp [SevenCharacters.dims] at hv
  omega

variable {m u v : Nat} {ds : List Nat}

/-- u — размерность активной части, v — размерность исходного типа. -/
theorem degree_bound (hpos : ∀ d ∈ ds, 0 < d)
    (hu : v ≤ u) (hs : u < activeCycles m ds) : m * (v + 1) ≤ ds.sum :=
  Nat.le_trans (Nat.mul_le_mul_left m (by omega : v + 1 ≤ activeCycles m ds))
    (cycle_bound m ds hpos).1

theorem at_least_fourteen (hpos : ∀ d ∈ ds, 0 < d) (hm : 2 ≤ m)
    (hv : v ∈ SevenCharacters.dims.drop 1) (hu : v ≤ u) (hs : u < activeCycles m ds) :
    14 ≤ ds.sum ∧ (m = 6 → 42 ≤ ds.sum) ∧ (v = 35 → 72 ≤ ds.sum) := by
  have hh := degree_bound hpos hu hs
  have ha := Nat.le_trans (Nat.mul_le_mul_right (v+1) hm) hh
  have hb := Nat.le_trans (Nat.mul_le_mul_left m (Nat.succ_le_succ (min_dimension hv))) hh
  omega

theorem fourteen (hpos : ∀ d ∈ ds, 0 < d) (hm : 2 ≤ m)
    (hv : v ∈ SevenCharacters.dims.drop 1) (hu : v ≤ u)
    (hs : u < activeCycles m ds) (hd : ds.sum = 14) :
    v = 6 ∧ m = 2 ∧ u = 6 ∧ activeCycles m ds = 7 ∧ ds = [2,2,2,2,2,2,2] := by
  obtain ⟨hl,he⟩ := cycle_bound m ds hpos
  have h6 := min_dimension hv
  have h7 : 7 ≤ activeCycles m ds := by omega
  have ha := Nat.le_trans (Nat.mul_le_mul_right (activeCycles m ds) hm) hl
  have hb := Nat.le_trans (Nat.mul_le_mul_left m h7) hl
  have hm' : m = 2 := by omega
  have hc : activeCycles m ds = 7 := by omega
  have hr := he (by rw [hc,hm',hd])
  rw [hc,hm'] at hr
  exact ⟨by omega,hm',by omega,hc,hr⟩

end Septic.Sheets
