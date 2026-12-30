import Septic.PriceSphericalTriple

/-! Записка 58. §5. Сигнатура (2,3,5) и порядок 60 без классификации конечных подгрупп PGL₂. -/
namespace Septic.Price
variable {b c a i j n g₀ : ℕ} {es : List ℕ}

private theorem defect_two (hb : 24 < b) (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12 ∧ i ∣ b) :
    defects b es ≤ es.length * (b-2) := by
  induction es with
  | nil => simp [defects]
  | cons i l ih =>
    rw [List.forall_mem_cons] at he
    have hu := ih he.2
    have hi : b/12 ≤ b/i := Nat.div_le_div_left he.1.2.1 (by have := he.1.1;omega)
    have hd : defects b (i::l) = b - b/i + defects b l := by simp [defects]
    rw [hd,List.length_cons,Nat.succ_mul]
    omega

private theorem spherical_length (hb : 24 < b)
    (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12 ∧ i ∣ b) (hr : RH b 0 g₀ es) :
    es.length = 3 ∧ g₀ = 0 := by
  unfold RH at hr
  have hg : g₀ = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*b) (show 1 ≤ g₀ by omega)
    omega
  rw [hg] at hr
  have hl := (defects_bounds b (es:=es) (fun i hi => (he i hi).1)).1
  have hu := defect_two hb he
  refine ⟨le_antisymm ?_ ?_,hg⟩
  · by_contra! h
    have := Nat.mul_le_mul_right b (show 4 ≤ es.length by omega)
    omega
  by_contra! h
  have := Nat.mul_le_mul_right (b-2) (show es.length ≤ 2 by omega)
  omega

private theorem spherical_sorted (hb : 24 < b)
    (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12 ∧ i ∣ b) (hr : RH b 0 g₀ es)
    (hp : es.Pairwise (· ≤ ·)) : es = [2,3,5] ∧ b = 60 := by
  obtain ⟨hl,rfl⟩ := spherical_length hb he hr
  obtain ⟨a,i,j,rfl⟩ : ∃ a i j : ℕ, es = [a,i,j] := by
    rcases es with _|⟨a,l⟩
    · simp at hl
    rcases l with _|⟨i,l⟩
    · simp at hl
    rcases l with _|⟨j,l⟩
    · simp at hl
    rcases l with _|⟨x,l⟩
    · exact ⟨a,i,j,rfl⟩
    · simp at hl
  simp only [List.forall_mem_cons] at he
  simp only [List.pairwise_cons,List.forall_mem_cons] at hp
  have h := he.1
  have hu := he.2.1
  have hv := he.2.2.1
  simp only [RH,defects,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hr
  have ha := Nat.div_le_self b a
  have hi := Nat.div_le_self b i
  have hj := Nat.div_le_self b j
  obtain ⟨rfl,rfl,rfl,hb'⟩ := spherical_triple hb h.1 hp.1.1 hp.2.1.1 hv.2.1 h.2.2
    hu.2.2 hv.2.2 (by omega)
  exact ⟨rfl,hb'⟩

theorem spherical (hb : 24 < b) (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12 ∧ i ∣ b)
    (hr : RH b 0 g₀ es) : es.Perm [2,3,5] ∧ b = 60 := by
  have hp := List.mergeSort_perm es (fun a b => decide (a ≤ b))
  have hs := spherical_sorted (es:=es.mergeSort (fun a b => decide (a ≤ b))) hb (fun i hi => he i (hp.mem_iff.mp hi))
    (g₀:=g₀) (by rw [RH,defects_perm b hp];exact hr) (List.sorted_mergeSort' (· ≤ ·) es)
  rw [hs.1] at hp
  exact ⟨hp.symm,hs.2⟩

end Septic.Price
