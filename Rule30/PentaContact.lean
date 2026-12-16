import Rule30.PentaVisits
import Rule30.FlarePinCopy

/-! Each chosen empty-tap appointment gets a prepared western receiver.
All earlier head and empty visits, with all their retries, are retained
on the same translated physical orbit. -/
namespace Rule30.Penta.Contact
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board)
open Observer (row headDate headSite)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (n k : Nat)

def shift := Pin.shift (Observer.date c p w n k) (Observer.site c p w n k)

def mounted := Pin.connect (row c w) (Observer.date c p w n k) (Observer.site c p w n k)

theorem detects :
    Column.detects (mounted c p w n k) ↔ line p w n=[] :=
  (Pin.detects ..).trans (Observer.actual c p w n k)

theorem silent (h : line p w n≠[]) : Column.Heartbeat.intact (mounted c p w n k) :=
  Pin.permanent (Bool.eq_false_iff.mpr (mt (Observer.actual c p w n k).mp h))

theorem pulse (u : Nat) :
    Column.Heartbeat.breaks (mounted c p w n k) u ↔
      line p w n=[] ∧ Pin.due (Observer.date c p w n k)=u :=
  (Pin.heard ..).trans (and_congr_left' (Observer.actual c p w n k))

theorem actual :
    run (mounted c p w n k) (Observer.date c p w n k) (Pin.place (Observer.date c p w n k))=true ↔
      line p w n=[] := by
  rw [mounted,Pin.reads]
  exact Observer.actual ..

theorem retained (u : Nat) (r : Int) (g : (board c w).tap (3*n+2)≤r) :
    run (mounted c p w n k) u (r+↑u+shift c p w n k)=run (row c w) u (r+↑u) := by
  apply Pin.original
  rw [Observer.site,Int.add_sub_cancel,Int.add_sub_cancel]
  exact g

theorem earlier {m : Nat} (l : m≤n) :
    run (mounted c p w n k) (headDate c p w m)
      (headSite c p w m+shift c p w n k)=true ↔ (line p w m).head?=some true := by
  rw [headSite,retained c p w n k _ _ (Int.le_of_lt ((board c w).decreasing (by omega)))]
  exact Observer.actualHead ..

theorem again {m : Nat} (l : m≤n) (r : Nat) :
    run (mounted c p w n k) (Observer.date c p w m r)
      (Observer.site c p w m r+shift c p w n k)=true ↔ line p w m=[] := by
  have g : (board c w).tap (3*n+2)≤(board c w).tap (3*m+2) := by
    rcases Nat.eq_or_lt_of_le l with rfl|e
    · exact Int.le_refl _
    exact Int.le_of_lt ((board c w).decreasing (by omega))
  rw [Observer.site,retained c p w n k _ _ g]
  exact Observer.actual ..

end Rule30.Penta.Contact
