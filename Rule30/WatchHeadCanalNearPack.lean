import Rule30.WatchHeadCanalNearCommon

/-! A generic conversion for encodings with a known Flare opening
and a blank east. Preserve the patch outside the deleted periods
and prove the complete trace by the two-counter Watch theorem. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500

def last (E : Encoding) (w : Bits) := E.start w+↑(E.data w).length
def trim (E : Encoding) (t : Bits → Nat) : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := Flare.site 0
  data w := List.ofFn fun i : Fin (last E w-↑(saved (t w))-Flare.site 0).toNat =>
    slide (t w) (E.row w) (Flare.site 0+↑i.val)

variable {E : Encoding} {w : Bits} {t : Bits → Nat} {T : Nat}

theorem lengthOfTrim :
    ((trim E t).data w).length=(last E w-↑(saved (t w))-Flare.site 0).toNat :=
  List.length_ofFn

theorem trailing (z : ∀k,E.right.read k=false) (i : Int) (l : last E w≤i) :
    E.row w i=false := by
  unfold last at l
  rw [Encoding.row,if_neg (by omega)]
  dsimp only
  split
  · omega
  exact z _

theorem compact (z : ∀k,E.right.read k=false) (a : t w=T)
    (g : calibrated (E.row w) T) :
    (trim E t).row w=slide T (E.row w) := by
  have q :
      (trim E t).row w=
        (Beat.encode (last E w-↑(saved (t w))-Flare.site 0).toNat
          (fun _ => slide (t w) (E.row w))).row w := rfl
  rw [q,a]
  apply Beat.assemble _ _ _ _ rfl (Window.armed (gateShift g)).1
  intro i l
  exact trailing z _ (by omega)

theorem activate (x : Row) (g : Key.Open (run x T) (Focus.station T) true) :
    calibrated x T := by
  rw [calibrated,show Cable.Oscillator.count T=Focus.station T by
    unfold Focus.station Cable.Oscillator.count;omega]
  exact g

theorem observation (z : ∀k,E.right.read k=false) (a : t w=T)
    (g : Key.Open (run (E.row w) T) (Focus.station T) true) :
    let x := (trim E t).row w
    let v := run (E.row w) T (Key.tap (Focus.station T))
    Window.Report x v (Window.date T) ∧ Window.Rhythm x v 0 (due T) := by
  have h := activate _ g
  dsimp only
  rw [compact z a h,show Key.tap (Focus.station T)=Cable.Oscillator.pin T by
    unfold Cable.Oscillator.pin;rw [show Focus.station T=Cable.Oscillator.count T by
      unfold Focus.station Cable.Oscillator.count;omega]]
  exact shifted h

end Rule30.SparseTag.Tide.Near
