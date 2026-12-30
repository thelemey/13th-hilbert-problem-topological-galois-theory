import Septic.SignWedges

/-! Записка 48, §§6–7. Обе части тождества (7). Ограничиваем
каждое из двух семейств одним индексом по очереди. -/
namespace Septic.SignAverages

variable {F V U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] (D : V →ₗ[F] V →ₗ[F] U)

def oneAt (p : Nat → V) (i j : Nat) : V := if i = j then p j else 0

theorem oneAt_sum (p : Nat → V) (i : Nat) (l : List Nat) (hd : l.Nodup) (hi : i ∈ l) :
    (l.map (oneAt p i)).sum = p i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    by_cases hij : i = j
    · subst j
      have hz := vanishing l (oneAt p i) (fun j hj => by
        simp [oneAt, show i ≠ j from fun hh => hn (hh.symm ▸ hj)])
      rw [hz]
      simp [oneAt]
    · rw [ih ht ((List.mem_cons.mp hi).resolve_left hij)]
      simp [oneAt, hij]

theorem restricted (p r : Nat → V) (i : Nat) (e : Edge) (he : e ∈ edges) :
    (if meets i e then cross D p r e else 0) =
      cross D (oneAt p i) r e + cross D p (oneAt r i) e := by
  have neq : (edges.all fun a => a.1 != a.2) = true := by decide +kernel
  have hn : e.1 ≠ e.2 := bne_iff_ne.mp (List.all_eq_true.mp neq e he)
  by_cases h : i = e.1
  · subst i
    simp [cross, meets, oneAt, hn]
  by_cases h' : i = e.2
  · subst i
    simp [cross, meets, oneAt, h, add_comm]
  simp [cross, meets, oneAt, h, h']

theorem incidence (p r : Nat → V) (hd : ∀ i, D (p i) (r i) = 0)
    (i : Nat) (hi : i ∈ labels) :
    incident (cross D p r) i =
      D (p i) (labels.map r).sum + D (labels.map p).sum (r i) := by
  have hn : labels.Nodup := by decide +kernel
  have dl : ∀ j, D (oneAt p i j) (r j) = 0 := by
    intro j
    by_cases h : i = j <;> simp [oneAt, h, hd]
  have dr : ∀ j, D (p j) (oneAt r i j) = 0 := by
    intro j
    by_cases h : i = j <;> simp [oneAt, h, hd]
  unfold incident
  rw [List.map_congr_left (restricted D p r i), List.sum_map_add,
    ← unsigned D _ _ dl, ← unsigned D _ _ dr, oneAt_sum p i labels hn hi,
    oneAt_sum r i labels hn hi]

theorem formula_seven (alt : ∀ x, D x x = 0) (h : Nat → F) (q : Nat → V)
    (i : Nat) (hi : i ∈ labels) :
    incident (term D h q) i =
      D (q i) (h i • (labels.map (rightCol h q)).sum -
        (h i)⁻¹ • (labels.map (leftCol h q)).sum) := by
  rw [← coefficient D alt, incidence D _ _ (diag D alt h q) i hi]
  rw [show leftCol h q i = h i • q i from rfl,
    show rightCol h q i = (h i)⁻¹ • q i from rfl, map_smul, LinearMap.smul_apply,
    map_smul, reverse_pair D alt (q i) (labels.map (leftCol h q)).sum, smul_neg,
    map_sub, map_smul, map_smul, sub_eq_add_neg]

theorem averaged [IsAddTorsionFree U] (alt : ∀ x, D x x = 0)
    (h : Nat → F) (q : Nat → V) {k : Nat} (hk : k ∈ [1,2,3])
    (hz : ∀ s ∈ layer k, D (labels.map (signed (leftCol h q) s)).sum
      (labels.map (signed (rightCol h q) s)).sum = 0) :
    D (labels.map (leftCol h q)).sum (labels.map (rightCol h q)).sum = 0 ∧
    ∀ i ∈ labels, D (q i) (h i • (labels.map (rightCol h q)).sum -
      (h i)⁻¹ • (labels.map (leftCol h q)).sum) = 0 := by
  have hw : ∀ s ∈ layer k, evaluate (term D h q) s = 0 := by
    intro s hs
    rw [← formula_five D alt]
    exact hz s hs
  constructor
  · rw [unsigned D _ _ (diag D alt h q), coefficient D alt]
    exact all_pairs _ hk hw
  · intro i hi
    rw [← formula_seven D alt h q i hi]
    exact at_label _ hk hw i hi

end Septic.SignAverages
