/-! Записка 38, §§6–7. Два блока из прямой со знаковым действием,
точность действия на разностях и пересечение с инерцией. -/
namespace Septic.SheetsBlocks
variable {Ω H F : Type}

/-- Одна орбита меток. На инвариантной прямой задано действие знаками.
Достаточно отличимости одной координаты от своей противоположной. -/
theorem colors [Neg F] (inv : ∀ a : F, - -a = a) (p : H → Ω → Ω) (s : H → Bool) (x : Ω → F)
    (o : Ω) (hn : x o ≠ -x o) (ht : ∀ i, ∃ g, p g o = i)
    (ha : ∀ g i, x (p g i) = if s g then -x i else x i) :
    ∃ b : Ω → Bool, b o = false ∧
      (∀ i, x i = if b i then -x o else x o) ∧
      ∀ g i, b (p g i) = (b i ^^ s g) := by
  classical
  let b := fun i => decide (x i ≠ x o)
  have he (i : Ω) : x i = if b i then -x o else x o := by
    obtain ⟨g,rfl⟩ := ht i
    unfold b
    rw [ha]
    cases s g <;> simp [Ne.symm hn]
  refine ⟨b,by simp [b],he,?_⟩
  intro g i
  have eq := ha g i
  rw [he (p g i),he i] at eq
  cases h₁ : b (p g i) <;> cases h₂ : b i <;> cases h₃ : s g <;>
    simp [h₁,h₂,h₃,inv,hn,Ne.symm hn] at eq ⊢

theorem seven {l : List Ω} (hl : l.length = 14) (b : Ω → Bool) (T : Ω → Ω)
    (hp : (l.map T).Perm l) (ht : ∀ i, b (T i) = !b i) (a : Bool) :
    (l.filter (fun i => b i == a)).length = 7 := by
  let q := fun i => b i == a
  change (l.filter q).length = 7
  have h := hp.countP_eq q
  rw [List.countP_map] at h
  have he : q ∘ T = fun i => decide (¬ q i) := by
    funext i
    cases a <;> simp [q,ht]
  rw [he] at h
  have hc := List.length_eq_countP_add_countP q (l := l)
  rw [← List.countP_eq_length_filter]
  omega

theorem companion {l : List Ω} (hd : l.Nodup) {b : Ω → Bool}
    (hs : ∀ a, (l.filter (fun i => b i == a)).length = 7) (i : Ω) :
    ∃ j, b j = b i ∧ i ≠ j := by
  let q := fun j => b j == b i
  have h : (l.filter q).length = 7 := hs (b i)
  have hd' : (l.filter q).Nodup := (List.filter_sublist (p := q) (l := l)).nodup hd
  have hc (j) (hj : j ∈ l.filter q) : b j = b i :=
    beq_iff_eq.mp (List.mem_filter.mp hj).2
  generalize l.filter q = m at h hd' hc
  match m with
  | [] | [_] => simp at h
  | u :: v :: _ =>
    have hn : u ≠ v := fun e => (List.nodup_cons.mp hd').1 (by simp [e])
    by_cases hu : i = u
    · exact ⟨v,hc v (by simp),hu.symm ▸ hn⟩
    · exact ⟨u,hc u (by simp),hu⟩

def diff [DecidableEq Ω] (i j k : Ω) : Int :=
  (if i = k then 1 else 0) - (if j = k then 1 else 0)

/-- Достаточно фиксировать каждую разность внутри одного блока. -/
theorem faithful [DecidableEq Ω] {l : List Ω} (hd : l.Nodup) {b : Ω → Bool}
    (hs : ∀ a, (l.filter (fun i => b i == a)).length = 7) {g : Ω → Ω}
    (hg : ∀ i j, b j = b i → diff (g i) (g j) = diff i j) :
    g = id := by
  funext i
  obtain ⟨j,hb,hn⟩ := companion hd hs i
  have h := congrFun (hg i j hb) i
  simp [diff,Ne.symm hn] at h
  change g i = i
  apply Classical.byContradiction
  intro he
  simp [he] at h
  split at h <;> omega

/-- Для инволюции, меняющей блоки, степень сохраняет блоки
только при тождественном действии на листах. -/
theorem inertia (T : Ω → Ω) (b : Ω → Bool) (o : Ω) (ht : ∀ i, b (T i) = !b i)
    (h2 : ∀ i, T (T i) = i) (n : Nat) :
    (∀ i, b (Nat.repeat T n i) = b i) → Nat.repeat T n = id := by
  have hc : Nat.repeat T n = id ∨ Nat.repeat T n = T := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      have he : Nat.repeat T (n+1) = T ∘ Nat.repeat T n := rfl
      rw [he]
      rcases ih with h|h
      · exact Or.inr (by rw [h];rfl)
      · exact Or.inl (by rw [h];exact funext h2)
  intro h
  rcases hc with h'|h'
  · exact h'
  · have e := h o
    rw [h',ht] at e
    cases hb : b o <;> simp [hb] at e

end Septic.SheetsBlocks
