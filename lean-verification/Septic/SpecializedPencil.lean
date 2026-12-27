import Septic.PencilSpeeds
import Septic.LargeJacobians
import Septic.LargeRegular

/-! Записка 47. Подстановка в произвольном семействе с общими
первыми струями. Все условия на все ветви выполняются одновременно. -/
namespace Septic
open Filter Diagram
open scoped Ultra
variable {ι k M : Type} [Field k] [Field M] [Algebra k M] {L : Ultrafilter ι}
    {a b c u : M} {x : Label → M} {t v : ι → Label → M}

theorem ultra_form_surjective (U : Form (Ultra L M)) : ∃ A, ultraForm L A = U := by
  choose f hf using fun i l => germ_surjective L M (U i l)
  exact ⟨fun s i l => f i l s,funext fun i => funext (hf i)⟩

theorem ultra_tuple_surjective {σ : Type} (z : σ → Ultra L M) :
    ∃ r, ultraTuple L r = z := by
  choose f hf using fun i => germ_surjective L M (z i)
  exact ⟨fun s i => f i s,funext hf⟩

theorem specialized_pencil [CharZero k] [IsAlgClosed M]
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (he : Algebra.trdeg k M = 3) (hu : Transcendental k u)
    (hg : AlgebraicIndependent M (Sum.elim (ultraTuple L t) (ultraTuple L v)))
    (d : Fin 3 → Derivation k M M)
    (hp : ∀ i j, d i (![a,b,c] j) = if j = i then 1 else 0)
    (hy : ∀ s i l, d i (t s l) = v s l * d i u) :
    ∀ᶠ s in (L : Filter ι), ∃ U W z,
      RegularPencil x (t s) U W z ∧ NonzeroJacobians d U W z ∧ OnPlane d u U W z := by
  letI : IsAlgClosed (Ultra L M) := ultra_closed L M
  let δ := Ultra.derivative L ∘ d
  let j := algebraMap M (Ultra L M)
  have hp' (i n) : δ i (j (![a,b,c] n)) = if n = i then 1 else 0 := by
    change j (d i (![a,b,c] n)) = _
    rw [hp,apply_ite j,map_one,map_zero]
  have hy' (i l) : δ i (ultraTuple L t l) = ultraTuple L v l * j (d i u) :=
    (large_eq (fun s => d i (t s l)) (fun s => v s l * d i u)).mpr
      (Eventually.of_forall fun s => hy s i l)
  obtain ⟨A,B,r,h,hj,hq⟩ := pencil_speeds hi hx he hu hg δ hp' (gradientRow d u) hy'
  obtain ⟨U,rfl⟩ := ultra_form_surjective A
  obtain ⟨W,rfl⟩ := ultra_form_surjective B
  obtain ⟨z,rfl⟩ := ultra_tuple_surjective r
  have hr := large_regular (x := fun _ => x) (T := t) (U := U) (W := W) (z := z) (L := L) h
  filter_upwards [hr,large_jacobians (d := d) hj,large_plane (d := d) (u := u) hq]
    with s h₁ h₂ h₃
  exact ⟨U s,W s,z s,h₁,h₂,h₃⟩

end Septic
