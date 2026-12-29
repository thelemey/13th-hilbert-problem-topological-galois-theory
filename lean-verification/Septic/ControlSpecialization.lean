import Septic.BranchSpeeds
import Septic.LargeBranch
import Septic.ControlArrows

/-! Записка 49, предложение 3. Одновременная специализация всех
диаграмм с сохранением ранга каждой промежуточной конфигурации. -/
namespace Septic.Control
open Filter Diagram
open scoped Ultra
variable {ι k M : Type} [Field k] [Field M] [Algebra k M] {L : Ultrafilter ι}
    {a b c u : M} {x : Label → M} {t v : ι → Label → M}

theorem arrows_specialization [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k M = 3) (hu : Transcendental k u)
    (hg : AlgebraicIndependent M (Sum.elim (ultraTuple L t) (ultraTuple L v)))
    (d : Fin 3 → Derivation k M M)
    (hp : ∀ i j, d i (![a,b,c] j) = if j = i then 1 else 0)
    (hy : ∀ s i l, d i (t s l) = v s l * d i (x l)) :
    ∀ᶠ s in (L : Filter ι), ∃ U W z,
      Prepared (IntermediateField.adjoin k {u}) x (t s) U W z ∧ Arrows k x (t s) U W z := by
  letI : IsAlgClosed (Ultra L M) := ultra_closed L M
  let δ := Ultra.derivative L ∘ d
  let j := algebraMap M (Ultra L M)
  have hp' (i n) : δ i (j (![a,b,c] n)) = if n = i then 1 else 0 := by
    change j (d i (![a,b,c] n)) = _
    rw [hp,apply_ite j,map_one,map_zero]
  have hy' (i l) : δ i (ultraTuple L t l) = ultraTuple L v l * j (d i (x l)) :=
    (large_eq (fun s => d i (t s l)) (fun s => v s l * d i (x l))).mpr
      (Eventually.of_forall fun s => hy s i l)
  obtain ⟨A,B,r,h,hj,hq,hb⟩ := branch_speeds hi hx he hu hg δ hp' d hp hy'
  obtain ⟨U,rfl⟩ := ultra_form_surjective A
  obtain ⟨W,rfl⟩ := ultra_form_surjective B
  obtain ⟨z,rfl⟩ := ultra_tuple_surjective r
  have hr := large_regular (x := fun _ => x) (T := t) (U := U) (W := W) (z := z) (L := L) h
  filter_upwards [hr,large_jacobians (d := d) hj,large_plane (d := d) (u := u) hq,
    large_branches (d := d) hb] with s h₁ h₂ h₃ h₄
  exact ⟨U s,W s,z s,⟨h₁,h₃.relative (trdeg_singleton hu)
    (IntermediateField.mem_adjoin_simple_self _ _) hu,d,h₂⟩,arrows he h₁ h₄⟩

end Septic.Control
