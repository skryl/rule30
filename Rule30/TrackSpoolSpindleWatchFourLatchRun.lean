import Rule30.TrackSpoolSpindleWatchFourLatchEdit

/-!
Two-way control on one Rule 30 orbit. The 25-tick control cycle is
fixed. Each half-step depends on the previous target. Editing either
interior pin when enabled produces the full corresponding future.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Latch
open Ruler (frame)
open StripPlan (Part)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

abbrev Bits := Bool × Bool
def phase (i : Nat) := decide (i%2=1)
def layout : Nat → Part
  | 0 => adapter
  | i+1 => gate (phase i)
def Active (z : Row) (j : Int) (i : Nat) (q : Bits) :=
  Port z j (key q.1 q.2) ∧ StripPlan.Ring.Loaded z j layout (i+1)
def update (v : Bool) (q : Bits) : Bits := (first v q.1 q.2,second v q.1 q.2)
def alternate (v : Bool) (q : Bits) : Bits := (altX v q.1,altC v q.2)
def states (i : Nat) (q : Bits) : Nat → Bits
  | 0 => q
  | n+1 => update (phase (i+n)) (states i q n)
def stamp (i : Nat) := 25*(i/2)+14*(i%2)
def shift (i : Nat) := 43*(i/2)+23*(i%2)
def Orbit (z : Row) (j : Int) (i : Nat) (q : Bits) :=
  ∀n, Active (frame z (stamp (i+n)-stamp i)) (j-↑(shift (i+n)-shift i)) (i+n) (states i q n)

theorem positive : StripPlan.Ring.Positive layout := by
  intro i
  cases i with
  | zero => exact (by decide : 0<18)
  | succ i =>
    rw [layout]
    cases phase i <;> decide

theorem cost (i : Nat) :
    stamp (i+1)=stamp i+(gate (phase i)).ticks ∧
    shift (i+1)=shift i+(gate (phase i)).width := by
  by_cases h : i%2=1
  · rw [phase,decide_eq_true h]
    change stamp (i+1)=stamp i+11 ∧ shift (i+1)=shift i+20
    unfold stamp shift
    omega
  rw [phase,decide_eq_false h]
  change stamp (i+1)=stamp i+14 ∧ shift (i+1)=shift i+23
  unfold stamp shift
  omega

variable {z : Row} {j : Int} {i : Nat} {q : Bits}

theorem Active.raw (h : Active z j i q) : z (j+11)=q.1 ∧ z (j+8)=q.2 := read h.1

theorem Active.next (h : Active z j i q) :
    Active (frame z (gate (phase i)).ticks) (j-↑(gate (phase i)).width) (i+1)
      (update (phase i) q) :=
  ⟨forward h.1 (h.2.ready positive 1),h.2.next positive (clear h.1 (phase i))⟩

theorem Active.run (h : Active z j i q) : Orbit z j i q := by
  intro n
  induction n with
  | zero =>
    rw [Nat.add_zero,Nat.sub_self,Nat.sub_self,Int.natCast_zero,Int.sub_zero,states]
    rw [show frame z 0=z by funext m; simp [frame,Rule30.run]]
    exact h
  | succ n ih =>
    have a : stamp i≤stamp (i+n) := by unfold stamp;omega
    have b : shift i≤shift (i+n) := by unfold shift;omega
    rw [states,←Nat.add_assoc,(cost (i+n)).1,(cost (i+n)).2,
      show stamp (i+n)+(gate (phase (i+n))).ticks-stamp i=
        stamp (i+n)-stamp i+(gate (phase (i+n))).ticks by omega,
      show j-↑(shift (i+n)+(gate (phase (i+n))).width-shift i)=
        j-↑(shift (i+n)-shift i)-↑(gate (phase (i+n))).width by omega,Ruler.add]
    exact ih.next

theorem Active.switched (h : Active z j i q) (l : hot (phase i) q.1 q.2=true) :
    let v := phase i
    sample z v (point j v)=pin v q.1 q.2 ∧
    trial z j v (point j v) = !pin v q.1 q.2 ∧
    (∀m,m≠point j v → trial z j v m=sample z v m) ∧
    Orbit (frame (trial z j v) 2) (j-↑(gate v).width) (i+1)
      (update v (alternate v q)) := by
  obtain ⟨a,b,c,d,e⟩ := edit h.1 (h.2.ready positive 1) l
  refine ⟨a,b,c,Active.run ⟨d,?_⟩⟩
  intro n
  rw [e _ (by omega)]
  exact h.next.2 n

end Rule30.TrackSpool.Spindle.Watch.Four.Latch
