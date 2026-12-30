/-! Записка 09. Первое несовпадение при интерполяции на орбите.
Метки представляют различные значения координат. -/
namespace Septic.DegreeSeparator

def unique : List Nat → List Nat
  | [] => []
  | a::s => if a ∈ s then unique s else a :: unique s

theorem mem_unique (b : Nat) (s : List Nat) : b ∈ unique s ↔ b ∈ s := by
  induction s with
  | nil => simp [unique]
  | cons a s ih =>
    rw [unique]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun he => he.elim (fun h' => h'.symm ▸ h) id⟩
    · simp [ih]

theorem once (s : List Nat) : (unique s).Nodup := by
  induction s with
  | nil => simp [unique]
  | cons a s ih =>
    rw [unique]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun he => h ((mem_unique a s).mp he),ih⟩

/-- На позиции a перечисляются параметры λ множителей xᵢ−λ.
Допустимые значения на этом шаге берутся из оставшейся части слова. -/
def forbidden (a : Nat) (s : List Nat) := (unique s).filter (· != a)

def survives : List Nat → List Nat → Prop
  | [], t => t = []
  | _::_, [] => False
  | a::s, b::t => b ∉ forbidden a s ∧ survives s t

theorem separate (s t : List Nat) (hp : s.Perm t) : survives s t ↔ s = t := by
  induction s generalizing t with
  | nil => simp [hp.symm.eq_nil, survives]
  | cons a s ih =>
    cases t with
    | nil => simp at hp
    | cons b t =>
      by_cases h : a = b
      · subst b
        simp [survives, forbidden, ih t hp.cons_inv]
      · have hb := hp.mem_iff.mpr (List.mem_cons_self (a := b) (l := t))
        have hm := (List.mem_cons.mp hb).resolve_left (Ne.symm h)
        have hf : b ∈ forbidden a s :=
          List.mem_filter.mpr ⟨(mem_unique b s).mpr hm,bne_iff_ne.mpr (Ne.symm h)⟩
        simp [survives,hf,h]

def degrees : List Nat → List Nat
  | [] => []
  | a::s => (forbidden a s).length :: degrees s

theorem profile : degrees [1,1,2,2,3,4,5] = [4,4,3,3,2,1,0] ∧
    (degrees [1,1,2,2,3,4,5]).sum = 17 := by decide +kernel

theorem weights (d : Nat) (hd : 10 ≤ d) : ∃ a b c : Nat, d = 5*a + 6*b + 7*c := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : 15 ≤ d
    · obtain ⟨a,b,c,he⟩ := ih (d-5) (by omega) (by omega)
      exact ⟨a+1,b,c,by omega⟩
    by_cases h10 : d = 10
    · exact ⟨2,0,0,by omega⟩
    by_cases h11 : d = 11
    · exact ⟨1,1,0,by omega⟩
    by_cases h12 : d = 12
    · exact ⟨1,0,1,by omega⟩
    by_cases h13 : d = 13
    · exact ⟨0,1,1,by omega⟩
    exact ⟨0,0,2,by omega⟩

theorem homogenize (i : Nat) (hi : i ≤ 17) : ∃ a b c : Nat, i + 5*a + 6*b + 7*c = 27 := by
  obtain ⟨a,b,c,h⟩ := weights (27-i) (by omega)
  exact ⟨a,b,c,by omega⟩

theorem threshold : Nat.gcd (29*24) 1260 = 12 ∧ 29*32*24 = 22272 ∧
    22284 = 24*928+12 ∧ 22275 ≤ 22284 ∧
    ∀ k : Nat, 22275 ≤ 24*k+12 → 22284 ≤ 24*k+12 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  omega

end Septic.DegreeSeparator
