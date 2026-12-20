import Rule30.TrackSpoolSpindleAxleDialMeterFoldWheel

/-!
Every idle epoch reuses the same 24 sites. The apparatus executes
the inverter on the normalized physical trit regardless of how many
full idle cycles were necessary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

def stock (j : Int) : Row := fun i=>
  if i<j-168 then decide (i%2=0) else keyWord.testBit (i-(j-168)).toNat
def mount (x : Row) (j : Int) (T : Nat) := board x (stock j) j T
def Okay (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  At x j n v ∧ Has (frame x 102) (j-168) 24 keyWord

variable {x : Row} {j : Int} {n k m T r : Nat} {v : Bool}

theorem installed (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    Okay (frame (mount x j T) T) j n v := by
  obtain ⟨u,g⟩ := launched h a (stock j)
  refine ⟨u,?_⟩
  have z : Below (frame (frame (mount x j T) T) 102) (stock j) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [mount,g _ (by omega),target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  intro i l
  rw [z _ (by omega),stock,if_neg (by omega),show (j-168+↑i-(j-168)).toNat=i by omega]

theorem Okay.walk (h : Okay x j n v) (l : k<n)
    (s : Has (frame x (poll k)) (j-168) 24 (turn k)) (z : r≤96) :
    Has (frame x (poll k+r)) (j-168) 24 (roll (turn k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact s
  | succ r ih =>
    have u := h.1.drive (k:=poll k+r) (by unfold poll;omega)
    rw [clock,show (poll k+r)%96=(6+r)%96 by unfold poll;omega] at u
    have a := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-168+↑(24:Nat)=j-144 by omega];exact u)
    have q := Dial.advance (b:=24) a 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at q
    intro i r
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact q i r

theorem Okay.rotor (h : Okay x j n v) (l : k≤n) :
    Has (frame x (poll k)) (j-168) 24 (turn k) := by
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have g := h.walk (k:=k) (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [returns,show poll k+96=poll (k+1) by unfold poll;omega] at g
    exact g

theorem Okay.ready (h : Okay x j (64*m) v) :
    Has (frame x (poll (64*m))) (j-168) 40 (join v) := by
  have w := h.rotor (Nat.le_refl _)
  rw [turn,show 64*m%64=0 by omega] at w
  exact w.append (by rw [show j-168+↑(24:Nat)=j-144 by omega];exact h.1.output)

theorem command (h : Has x (j-168) 40 (join v)) :
    Has (frame x 15) (j-168) 16 (trit.state (key v)) := by
  obtain ⟨l,g⟩ := table v
  exact (clip h 5 (by omega)).replace l g

theorem after (h : Pending x j (T+wait (64*m) v) true) (a : 12∣T) :
    Has (frame (mount x j T) (T+poll (64*m)+15)) (j-168) 16
      (trit.state (key v)) := by
  rw [Ruler.add _ (T+_),Ruler.add]
  exact command (installed h a).ready

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Wheel
