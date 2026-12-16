import Rule30.QueueVetoRekeyCalendar
import Rule30.QueueVetoChorusResult

/-! Cut the ranks strictly past a selected head, and send one of
that rank's retries to a public deadline. At time one the actual
installed row, in translated coordinates, supplies the reader. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Chorus (deadline place Slot delta mount)
open Ruler (frame)

variable (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat)

def lead := frame q.e.seed (q.P*s)
def site := q.tap (rank k)+↑(whenRaw p q w s k r)
def shift := delta (horizon p q k r) (whenRaw p q w s k r) (site p q w s k r)
def offset := shift p q w s k r+279
def boundary := place (horizon p q k r) (whenRaw p q w s k r)+279
def dueAt := deadline (horizon p q k r)
def wire := mount (horizon p q k r) (lead q s) (whenRaw p q w s k r) (site p q w s k r)
def row := Chorus.install (dueAt p q k r) (wire p q w s k r)
def back := frame (Beam.east (row p q w s k r) (-offset p q w s k r)) 1
def output := q.after (q.stream s) (pick p q w s k r) (q.tap (rank k))

theorem enter : frame (lead q s) 1=q.stream s := by
  rw [lead,←Ruler.add,q.fromSeed]

theorem mounted : run (wire p q w s k r) (whenRaw p q w s k r)
    (place (horizon p q k r) (whenRaw p q w s k r))=output p q w s k r := by
  rw [wire,Slot.same]
  change frame (lead q s) (whenRaw p q w s k r) (q.tap (rank k))=_
  rw [whenRaw,Nat.add_comm,Ruler.add,enter]
  rfl

theorem linked (h : 2∣q.P) : Chorus.Wire (wire p q w s k r)
    (horizon p q k r) (whenRaw p q w s k r) (output p q w s k r=true) :=
  ⟨suitable p q w s k r h,Slot.cover ..,by rw [mounted]⟩

theorem right (h : 2∣q.P) (j : Int) (l : q.tap (rank k)≤j) (u : Nat) :
    run (row p q w s k r) u (j+↑u+offset p q w s k r)=run (lead q s) u (j+↑u) := by
  have g := linked p q w s k r h
  have z : 2-↑(dueAt p q k r)+↑u≤j+↑u+shift p q w s k r := by
    have a := g.slot.fits.1
    unfold shift delta site
    omega
  rw [row,dueAt,offset,←Int.add_assoc,Chorus.rays g.input.toReadyAt _ _ z,wire,shift]
  exact Slot.retained _ _ _ _ (by unfold site;omega)

theorem observed (h : 2∣q.P) (j : Int) (l : q.tap (rank k)≤j) (u : Nat) :
    q.after (back p q w s k r) u j=q.after (q.stream s) u j := by
  rw [Panel.after,back,←Ruler.add,Panel.after,←enter,←Ruler.add,
    frame,Beam.translate,Int.sub_neg]
  exact right p q w s k r h _ l _

theorem retained (h : 2∣q.P) : Past.Retains q (q.stream s) (back p q w s k r) k := by
  intro j l u
  apply observed p q w s k r h
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · exact Int.le_refl _
  exact Int.le_of_lt (q.decreasing (by unfold rank;omega))

end Rule30.QueueVeto.Rekey
