import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowReuse
import Rule30.TrackSpoolSpindleAxleDialMemory

/-!
One scaled signed tape. A zero final payload enables the parity
packet and decrements the low pair of the generated count. A final
constant-zero operation can always request this without changing the
sum or reading any operand again.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Ruler (frame)
open Packet (Has trit)
open Bank (Boot)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

def close (w : ListOf) := w++[((0,false),0)]
def input (x : Row) (T : Nat) (w : ListOf) :=
  Meter.mount x T (cap (chain 64 w))
def machine (x : Row) (T : Nat) (w : ListOf) :=
  mount (input x T w) (Drive.site T 64 w.length) (epoch T 64 w.length)
def Runs (z : Row) (T : Nat) (w : ListOf) (b : Bool) :=
  let j := Drive.site T 64 w.length
  let r := epoch T 64 w.length
  let n := 64*(count w b).toNat
  let v := Meter.value w b
  let y := frame z r
  Okay y j n v ∧
    Has (frame z (r+wait n v)) j 16 (trit.state 2) ∧
    Past z (j-176-306-3*↑r)

theorem closed (w : ListOf) (b : Bool) :
    count (close w) b=count w b ∧ Meter.value (close w) b=false := by
  induction w generalizing b with
  | nil => cases b <;> exact ⟨rfl,rfl⟩
  | cons e w ih =>
    rw [close,List.cons_append,←close,count,count,Meter.value,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

variable {x : Row} {T L : Nat} {b : Bool} {w : ListOf}

theorem run (h : Boot x T L b) (l : 0≤count w b) :
    Runs (machine x T w) T w b := by
  obtain ⟨a,u⟩ := across h 64 w l
  have q := installed (Zero.pending u) a
  refine ⟨q,?_,?_⟩
  · rw [Ruler.add]
    exact q.1.2.2
  have f : Past (stock (Drive.site T 64 w.length)) (Drive.site T 64 w.length-176) :=
    fun _ l=>if_pos l
  exact Drive.background (j:=Drive.site T 64 w.length) f (by omega) (by omega) _

theorem Runs.answer (g : Runs x T (close w) b) :
    let j := Drive.site T 64 (close w).length
    let r := epoch T 64 (close w).length
    let n := (count w b).toNat
    let y := frame x r
    Okay y j (64*n) false ∧
    Has (frame x (r+fireAt n)) (j-175) 16 (trit.state (key (parity n))) ∧
    (∀k,k<n → frame x (r+fireAt k+2) (j-164)=false) ∧
    frame x (r+fireAt n+2) (j-164)=parity n ∧
    result (frame x (r+readAt n)) j=(n%4+3)%4 := by
  have a := g.1
  rw [(closed w b).1,(closed w b).2] at a
  have u := a.lower
  obtain ⟨s,e⟩ := u.last
  have v := (a.read (Nat.le_refl _)).1
  rw [show hit (count w b).toNat (count w b).toNat false=true by simp [hit,live,endMark],
    Bool.toNat_true] at v
  dsimp only
  refine ⟨a,?_,?_,?_,?_⟩
  · rw [Ruler.add]
    exact u.trit
  · intro k l
    rw [Nat.add_assoc,Ruler.add]
    exact s k l
  · rw [Nat.add_assoc,Ruler.add]
    exact e
  rw [Ruler.add,v]
  omega

theorem east (x : Row) (T : Nat) (w : ListOf) : Agree (machine x T w) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [machine,mount,board,if_neg (by unfold Drive.site;omega),
    input,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
