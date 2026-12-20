import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeRhythm

/-!
A generated control digit selects the physical location of the
next stored bit. Both alternatives keep that bit at a low
separator. The earlier bit toggles and determines each carry.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
set_option maxRecDepth 9600
set_option maxHeartbeats 4400000

def command (b : Bool) : Int := if b then 129 else 135

def lower : Bool → Bool → Block
  | false,false => (120,0x711f52bc6b38a17897243cfe2be12)
  | false,true  => (120,0x16ceb33d51cbf27b15821766f36312)
  | true,false  => (114,0x195b7df61574717897243cfe2be12)
  | true,true   => (114,0x18069a22a4f177b15821766f36312)

def core (b u q : Bool) := extend (lower b q) u
def change (b u q : Bool) := u ^^ (b == q)

theorem settled : ∀b u q,covers (scan (fringe (endWord b u q)) 402) (core b u q) := by
  decide +kernel

theorem coreStep : ∀b u q,covers (scan (core b u q) 3) (core b (change b u q) (!q)) := by
  decide +kernel

structure At (x : Row) (t : Nat) (b u q : Bool) : Prop where
  clock : Rhythm x t
  data : Known (ray x t) (core b u q)

variable {x : Row} {t k : Nat} {b u q : Bool}

theorem Input.start (h : Input (ray x t) b u q) :
    At x (t+516) b u q := by
  rw [show t+516=t+114+402 by omega]
  exact ⟨h.clock.later (by decide),(h.clock.run h.supply.2 402).narrow (settled b u q)⟩

theorem At.next (h : At x t b u q) : At x (t+3) b (change b u q) (!q) :=
  ⟨h.clock.later (by decide),(h.clock.run h.data 3).narrow (coreStep b u q)⟩

theorem At.visit (h : At x t b u q) (k : Nat) :
    ∃r a,At x (t+3*k) b r a := by
  induction k with
  | zero => exact ⟨_,_,h⟩
  | succ k ih =>
    obtain ⟨r,a,z⟩ := ih
    rw [show t+3*(k+1)=t+3*k+3 by omega]
    exact ⟨_,_,z.next⟩

theorem At.read (h : At x t b u q) :
    ray x t 23=q ∧ ray x t 79=b ∧ ray x t (command b)=u := by
  have z : ∀b u q,64<(core b u q).1 ∧ (lower b q).1<(core b u q).1 ∧
      (core b u q).2.testBit 8=q ∧ (core b u q).2.testBit 64=b ∧
      (core b u q).2.testBit (lower b q).1=u := by decide +kernel
  obtain ⟨f,g,i,j,l⟩ := z b u q
  rw [h.data _ g,show (15:Int)+↑(lower b q).1=command b by cases b<;>cases q<;>rfl] at l
  exact ⟨(h.data 8 (by omega)).symm.trans i,(h.data 64 f).symm.trans j,l⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
