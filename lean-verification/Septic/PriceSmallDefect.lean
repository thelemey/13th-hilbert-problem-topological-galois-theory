import Septic.PriceTriangleLcm

/-! Записка 58. §§7–8. Любая сигнатура ниже границы Гурвица имеет НОК не более тридцати. -/
namespace Septic.Price
variable {b c a i j n g₀ g m : ℕ} {es : List ℕ}

private theorem defect_upper (hb : 24 < b) (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12) :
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

private theorem sorted_lcm (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12)
    (hp : es.Pairwise (· ≤ ·)) (hl : 3 ≤ es.length) (hu : es.length ≤ 4)
    (hd : 42 * defects b es < 85 * b) : joinOrders es ≤ 30 := by
  rcases es with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨i,l⟩
  · simp at hl
  rcases l with _|⟨j,l⟩
  · simp at hl
  have ha := Nat.div_le_self b a
  have hi := Nat.div_le_self b i
  have hj := Nat.div_le_self b j
  rcases l with _|⟨n,l⟩
  · simp only [List.forall_mem_cons] at he
    simp only [List.pairwise_cons,List.forall_mem_cons] at hp
    simp only [defects,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hd
    exact triangle_lcm (b:=b) he.1.1 hp.1.1 hp.2.1.1 he.2.2.1.2 (by omega)
  have hn := Nat.div_le_self b n
  rcases l with _|⟨x,l⟩
  · simp only [List.forall_mem_cons] at he
    simp only [List.pairwise_cons,List.forall_mem_cons] at hp
    simp only [defects,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hd
    exact quad_lcm (b:=b) he.1.1 hp.1.1 hp.2.1.1 hp.2.2.1.1 (by omega)
  simp only [List.length_cons] at hu
  omega

theorem small_defect (hb : 24 < b) (he : ∀ i ∈ es, 2 ≤ i ∧ i ≤ 12)
    (hr : RH b g g₀ es) (hg : 84*g < 84+b) : joinOrders es ≤ 30 := by
  unfold RH at hr
  have hd := (defects_bounds b (es:=es) (fun i hi => (he i hi).1)).1
  by_cases hh : es = []
  · rw [hh];decide
  have hl := List.length_pos_iff.mpr hh
  have hz : g₀ = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*b) (show 1 ≤ g₀ by omega)
    have := Nat.mul_le_mul_right b (show 1 ≤ es.length by omega)
    omega
  rw [hz,mul_zero] at hr
  have hu : es.length ≤ 4 := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hl' : 3 ≤ es.length := by
    by_contra! h
    have := Nat.mul_le_mul_right (b-2) (show es.length ≤ 2 by omega)
    have := defect_upper hb he
    omega
  have hp := List.mergeSort_perm es (fun a b => decide (a ≤ b))
  rw [← joinOrders_perm hp]
  exact sorted_lcm (b:=b) (fun i hi => he i (hp.mem_iff.mp hi))
    (List.sorted_mergeSort' (· ≤ ·) es) (by rwa [hp.length_eq]) (by rwa [hp.length_eq])
    (by rw [defects_perm b hp];omega)

end Septic.Price
