import Rule30.CopperGuardDuetTime
import Rule30.CopperGuardCompactEncoding
/-!
One finite patch, fixed exterior periods, direct register
readback on the actual evolution, and a stationary local alarm.
The installation needs no call to the four-state evaluator.
-/
namespace Rule30.Copper.GuardDuet.Board
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open QueueVeto
set_option maxRecDepth 8192
variable (b : Board)

open Repetition (Failed)
open Watched (alarm)
open Watched.Control.Motion.Duet (Map second compute)
open Watched.Control.Motion.Duet renaming first → primary

def lodge : GuardCompact.Lodge where
  time := b.trigger
  port := b.station
  roof := b.crown+↑b.socket.width
  load _ := b.line
  panel _ := b.response.1
  clear _ i l := by rw [b.header _ (by omega),top,b.socket.north _ (by omega)]

def links := GuardCompact.links b.trigger
def shift := b.station-41*↑b.links
def due := GuardCompact.due b.trigger
def row := (GuardCompact.encoding b.lodge).row []
def point (t : Nat) (i : Int) := i+↑t-b.shift

def encode (f : Word → Board) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := GuardCompact.floor (f w).lodge+1
  data w := (GuardCompact.encoding (f w).lodge).data []

theorem encoded (f : Word → Board) (w : Word) : (encode f).row w=(f w).row := by
  funext i
  rw [row,Encoding.row,Encoding.row]
  rfl

theorem placed : b.row=Copper.place b.line b.shift :=
  GuardCompact.installed b.lodge []

theorem physical (t : Nat) (i : Int) :
    run b.row t (b.point t i)=frame b.line t i := by
  rw [placed,Copper.translate,point,show b.shift+(i+↑t-b.shift)=i+↑t by omega]
  rfl

theorem moving (w : Word) (j : Nat) (i : Int) :
    run b.row (b.commandAt w j) (b.point (b.commandAt w j) i)=
      (b.clock w).row (b.stamp w j) i := by rw [physical,projection]

theorem intermediate (f g : List Map) (e : b.fs=f++g) :
    let y := run b.row (b.instant f.length)
    let k := b.site g.length-b.shift
    y (k+4)=primary (compute f b.seed) ∧ y (k+36)=second (compute f b.seed) := by
  dsimp only
  rw [placed,Copper.translate,Copper.translate,
    show ∀a c d : Int,a+(c-a+d)=c+d by intros;omega,
    show ∀a c d : Int,a+(c-a+d)=c+d by intros;omega]
  exact b.registers _ _ e

theorem report (q : b.good=true) : Watched.Control.First b.row b.due :=
  GuardCompact.report b.lodge [] (b.response.2.trans (by rw [bad,q];rfl))

theorem never (q : b.good=false) (t : Nat) : ¬alarm.fires (run b.row t) :=
  GuardCompact.quiet b.lodge [] (b.response.2.trans (by rw [bad,q];rfl)) _

theorem decision : alarm.eventually b.row ↔ b.good=true := by
  rw [row,GuardCompact.exactAlarm]
  change run b.line b.trigger (b.station+31)=false ↔ _
  rw [b.response.2,bad]
  simp

theorem heartbeat : Failed (run b.row) 0 ↔ b.good=true := by
  rw [row,GuardCompact.broken]
  change run b.line b.trigger (b.station+31)=false ↔ _
  rw [b.response.2,bad]
  simp

theorem noPremature (t : Nat) (l : t<b.due) : ¬alarm.fires (run b.row t) := by
  cases q : b.good
  · exact b.never q t
  exact (b.report q).2 t l

end Rule30.Copper.GuardDuet.Board
