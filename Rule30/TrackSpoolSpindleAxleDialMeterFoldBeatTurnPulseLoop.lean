import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseGate

/-!
Each output written at offsets +1 and +2 is physically present
as the corresponding input at the next poll. The terminal poll
also executes its two-tick operation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def time (k : Nat) := tick 1 k
def site (k : Nat) := siteAt k+2
def poll (z : Row) (k : Nat) := Rule30.run z (time k)
def out (z : Row) (k : Nat) := written (poll z k) (site k)
def pin (z : Row) (k : Nat) := poll z k (site k+4)
def board (w : Row) (n : Nat) (v p x y : Bool) := patch (Turn.board w n v x y) p

structure Running (z w : Row) (n : Nat) (v p x y : Bool) : Prop where
  land : Contact.Landed z w (result x y) 1
  start : Loaded (frame z 1) (init p x y) n v

variable {z w : Row} {p x y v : Bool} {n k : Nat} {s : State}

theorem live (w : Row) (n : Nat) (v p x y : Bool) :
    Running (board w n v p x y) w n v p x y :=
  ⟨quiet (Turn.live w n v x y).land p,ensure (input w n v x y) rfl rfl rfl p⟩

theorem present (h : Loaded (frame z 1) s n v) (l : k≤n) :
    Has (poll z k) (site k) 5 (sample s n k v).bits := by
  intro i r
  have g := visit h.1 h.2 l i r
  rw [←Ruler.add,←Ruler.add,frame,show 1+(12+(144+12288*k))=time k by unfold time tick;omega,
    show (201:Int)-195+↑i+↑(time k)=site k+↑i by unfold time tick site siteAt;omega] at g
  exact g

theorem before (l : k<n) : sample s n k v=exec s k := by
  rw [sample,State.release,decide_eq_false (by omega : k≠n)]
  simp

theorem enabled (s : State) (k : Nat) : (exec s k).en=s.en := by
  induction k with
  | zero => rfl
  | succ k ih => rw [exec,(count _).2.1,ih]

theorem Running.write (h : Running z w n v p x y) (l : k≤n) :
    let s := exec (init p x y) k
    read (poll z k) (site k)=s.value ∧
    pin z k=(p ^^ (decide (k=n) && !v)) ∧
    out z k=(s.value+if pin z k then (if s.dir then 1 else 3) else 0)%4 := by
  have a := present h.start l
  obtain ⟨u,g⟩ := operation a
  have t := (sites a).2.2.2.2.1
  have b : pin z k=(p ^^ (decide (k=n) && !v)) := by
    unfold pin
    rw [t,sample,State.release,enabled]
    rfl
  exact ⟨u,b,by rw [out,g,amount,←t];rfl⟩

theorem Running.reread (h : Running z w n v p x y) (l : k<n) :
    let i := site k
    let j := site (k+1)
    Rule30.run (poll z k) 1 (i+3)=poll z (k+1) (j+2) ∧
    Rule30.run (poll z k) 2 (i+2)=poll z (k+1) j ∧
    out z k=read (poll z (k+1)) j := by
  have a := present h.start (Nat.le_of_lt l)
  rw [before l] at a
  have d := present h.start (show k+1≤n by omega)
  obtain ⟨_,_,_,_,_,u,r⟩ := sites a
  obtain ⟨e,_,f,_⟩ := sites d
  have g := (operation a).2
  rw [←(count _).1] at g
  exact ⟨u.trans f.symm,r.trans e.symm,g.trans (operation d).1.symm⟩

theorem Running.cause (h : Running z w n v p x y) (l : k≤n) :
    let r := poll z k
    let i := site k
    written (switch r i true) i≠written (switch r i false) i :=
  branch (present h.start l)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
