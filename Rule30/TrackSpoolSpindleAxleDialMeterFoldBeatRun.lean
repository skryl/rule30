import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeat
import Rule30.TrackSpoolSpindleAxleDialMemory

/-!
An idle 6144-tick interval accepts all four initial pairs in both
phases. It physically writes the decremented pair back in place and
switches the phase. One such interval is available before each later
visit to a pending q2 pulse.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Ruler (frame)
open Packet (Has trit)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6900

def readAt (k : Nat) := poll (64*k)
def Sweep (x : Row) (j : Int) :=
  ∀i,i<6144 → Has (frame x i) (j-144) 2 (clock (6+i))
def Stored (x : Row) (j : Int) (a : Bool) (s : Pair) :=
  Has x (j-196) 52 (pack a s)
def Live (x : Row) (j : Int) (n : Nat) (v : Bool) (s : Pair) :=
  At x j (64*n) v ∧ Stored (frame x 102) j s.2 s

variable {x y : Row} {j : Int} {n k r i : Nat} {a v e : Bool} {s : Pair}

theorem Sweep.go (h : Sweep x j) (u : k<64)
    (b : Has (frame x (96*k)) (j-196) 52 (turn e i)) (l : r≤96) :
    Has (frame x (96*k+r)) (j-196) 52 (roll (turn e i) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact b
  | succ r ih =>
    have w := h (96*k+r) (by omega)
    rw [clock,show (6+(96*k+r))%96=(6+r)%96 by omega] at w
    have g := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-196+↑(52:Nat)=j-144 by omega];exact w)
    have q := Dial.advance (b:=52) g 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at q
    intro m r
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact q m r

theorem Sweep.roam (h : Sweep x j) (b : Has x (j-196) 52 (turn e i)) (l : k≤64) :
    Has (frame x (96*k)) (j-196) 52 (turn e (i+k)) := by
  induction k with
  | zero => rw [show 96*0=0 by rfl,show frame x 0=x by funext i;simp [frame,Rule30.run]];exact b
  | succ k ih =>
    have g := h.go (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [returns,show 96*k+96=96*(k+1) by omega, Nat.add_assoc] at g
    exact g

theorem Sweep.write (h : Sweep x j) (b : Stored x j a s) :
    Stored (frame x 6144) j (!a) (dec s) := by
  obtain ⟨g,u⟩ := alignment a s
  unfold Stored at b ⊢
  rw [←g] at b
  rw [←u]
  have z := h.roam (k:=64) (e:=a ^^ s.2) (i:=back a s) b (by decide)
  rw [show 96*64=6144 by rfl] at z
  exact z

theorem Sweep.also (h : Sweep x j) (g : Agree y x (j-144)) : Sweep y j := by
  intro t l i z
  rw [g.front t _ (by omega)]
  exact h t l i z

theorem Live.clocked (h : Live x j n v s) (a : k<n) :
    Sweep (frame x (readAt k)) j := by
  intro i l
  rw [←Ruler.add]
  have q := h.1.drive (k:=readAt k+i) (by unfold readAt poll;omega)
  rw [clock,show (readAt k+i)%96=(6+i)%96 by unfold readAt poll;omega] at q
  exact q

theorem Live.read (h : Live x j n v s) (a : k≤n) :
    Stored (frame x (readAt k)) j (runFrom s k).2 (runFrom s k) := by
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have w := (h.clocked (k:=k) a).write (ih (by omega))
    rw [←Ruler.add,show readAt k+6144=readAt (k+1) by unfold readAt poll;omega] at w
    exact w

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
