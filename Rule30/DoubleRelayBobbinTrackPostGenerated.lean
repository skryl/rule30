import Rule30.DoubleRelayBobbinTrackPostExterior

/-! Trace every generated digit back to the earlier high which
appended it. Both commands are physical on the mounted orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Landing
open TrackLanding (Slot site date)
open TrackTriplet (rest stream init)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {i : Nat} {H : Prop}

def written (P w : Word) (i j : Nat) (b : Bool) :=
  stream P w j=true ∧ j+(rest P w j).length≤i ∧
  (HiddenTile.Ivy.Fifo.table (Latch.table P) j)[i-(j+(rest P w j).length)]?=some b

theorem origin (l : (init w).length≤i) {j : Nat} (q : j≤i) {b : Bool}
    (g : (rest P w j)[i-j]?=some b) :
    ∃m<j,written P w i m b := by
  induction j with
  | zero =>
    change (init w)[i-0]?=some b at g
    rw [Nat.sub_zero,List.getElem?_eq_none l] at g
    contradiction
  | succ j ih =>
    rw [rest,HiddenTile.Ivy.Fifo.tick] at g
    change (HiddenTile.Ivy.Fifo.takeOne _ (rest P w j))[i-(j+1)]?=some b at g
    cases u : rest P w j with
    | nil => rw [u] at g;simp [HiddenTile.Ivy.Fifo.takeOne] at g
    | cons x v =>
      rw [u] at g
      have early (e : v[i-(j+1)]?=some b) : ∃m<j+1,written P w i m b := by
        obtain ⟨m,r,s⟩ := ih (by omega) (by
          rw [u,show i-j=i-(j+1)+1 by omega,List.getElem?_cons_succ]
          exact e)
        exact ⟨m,by omega,s⟩
      cases x with
      | false => exact early g
      | true =>
        change (v++HiddenTile.Ivy.Fifo.table (Latch.table P) j)[i-(j+1)]?=some b at g
        by_cases e : i-(j+1)<v.length
        · rw [List.getElem?_append_left e] at g
          exact early g
        rw [List.getElem?_append_right (by omega)] at g
        refine ⟨j,by omega,?_,?_,?_⟩
        · change (rest P w j).headD false=true
          rw [u];rfl
        · rw [u,List.length_cons];omega
        rw [u,List.length_cons,show i-(j+(v.length+1))=i-(j+1)-v.length by omega]
        exact g

theorem generated (h : Latch.Emitter P w H) (l : (init w).length≤i) :
    ∃j<i,written P w i j (stream P w i) := by
  apply origin l (Nat.le_refl i)
  rw [Nat.sub_self]
  change (rest P w i)[0]?=some ((rest P w i).headD false)
  have g : rest P w i≠[] := h.ongoing i
  cases e : rest P w i with
  | nil => exact False.elim (g e)
  | cons => rfl

theorem previous (h : Latch.Emitter P w H) (l : (init w).length≤i) (a : Slot) (y : Row) :
    let x := installed y P w i a
    ∃j<i,written P w i j (run x (date P w i a) (site P w i a)) ∧
      ∀r : Slot,date P w j r<date P w i a ∧ run x (date P w j r) (site P w j r)=true := by
  obtain ⟨j,s,g⟩ := generated h l
  dsimp only
  rw [prior i a y h _ _ (by omega)]
  exact ⟨j,s,g,fun r => ⟨(TrackLanding.moving h s r a).2,
    (prior i a y h _ _ (by omega)).trans g.1⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Landing
