import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatEnd
import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowBoard

/-!
The register is loaded from its own initial setting. The signed tape
controls both the duration of the run and its terminal operation.
No actual contact date is used to install the register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Ruler (frame)
open Packet (Has trit)
open Bank (Boot)
open Zero (Pending)
open HiddenTile.Restart (Past)
open Parity.Borrow (close closed)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

def stock (j : Int) (s : Pair) : Row := fun i=>
  if i<j-196 then decide (i%2=0) else (pack s.2 s).testBit (i-(j-196)).toNat
def mount (x : Row) (j : Int) (T : Nat) (s : Pair) := board x (stock j s) j T
def machine (x : Row) (T : Nat) (w : ListOf) (s : Pair) :=
  mount (Parity.Borrow.input x T w) (Drive.site T 64 w.length) (epoch T 64 w.length) s
def Runs (z : Row) (T : Nat) (w : ListOf) (b : Bool) (s : Pair) :=
  let j := Drive.site T 64 w.length
  let r := epoch T 64 w.length
  let n := (count w b).toNat
  let v := Meter.value w b
  let y := frame z r
  Live y j n v s ∧
    Has (frame z (r+wait (64*n) v)) j 16 (trit.state 2) ∧
    Past z (j-196-306-3*↑r)

variable {x : Row} {T L n : Nat} {j : Int} {v b : Bool} {w : ListOf} {s : Pair}

theorem installed (h : Pending x j (T+wait (64*n) v) true) (a : 12∣T) (s : Pair) :
    Live (frame (mount x j T s) T) j n v s := by
  obtain ⟨u,g⟩ := launched h a (stock j s)
  refine ⟨u,?_⟩
  have z : Below (frame (frame (mount x j T s) T) 102) (stock j s) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [mount,g _ (by omega),target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  intro i l
  rw [z _ (by omega),stock,if_neg (by omega),show (j-196+↑i-(j-196)).toNat=i by omega]

theorem run (h : Boot x T L b) (l : 0≤count w b) (s : Pair) :
    Runs (machine x T w s) T w b s := by
  obtain ⟨a,u⟩ := across h 64 w l
  have q := installed (Zero.pending u) a s
  refine ⟨q,?_,?_⟩
  · rw [Ruler.add]
    exact q.1.2.2
  have f : Past (stock (Drive.site T 64 w.length) s) (Drive.site T 64 w.length-196) :=
    fun _ l=>if_pos l
  exact Drive.background (j:=Drive.site T 64 w.length) f (by omega) (by omega) _

theorem Runs.answer (g : Runs x T (close w) b s) :
    let j := Drive.site T 64 (close w).length
    let r := epoch T 64 (close w).length
    let n := (count w b).toNat
    let y := frame x r
    Live y j n false s ∧
    (∀k,k<n → mark y j k=true) ∧ mark y j n=false ∧
    val (last y j n)=(4-((val s+3*n)%4))%4 := by
  have a := g.1
  rw [(closed w b).1,(closed w b).2] at a
  obtain ⟨c,u,_,z⟩ := a.finish
  exact ⟨a,c,u,z⟩

theorem east (x : Row) (T : Nat) (w : ListOf) (s : Pair) : Agree (machine x T w s) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [machine,mount,board,if_neg (by unfold Drive.site;omega),
    Parity.Borrow.input,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
