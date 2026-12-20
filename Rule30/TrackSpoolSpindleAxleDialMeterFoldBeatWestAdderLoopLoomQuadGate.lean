import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadStage

/-!
All 64 triangular maps (L,H) -> (f(L),g(L,H)) fit a common physical slot.
The six truth-table bits choose three routes independently of both stored bits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
set_option maxRecDepth 7300
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 1024

structure Gate where
  low : Bool → Bool
  high : Bool → Bool → Bool

def apply (a : Gate) (r : Reg) : Reg := ⟨a.low r.lo,a.high r.lo r.hi⟩
def gate (a b c d e f : Bool) : Gate :=
  ⟨fun l=>if l then b else a,
   fun l h=>if h then (if l then f else e) else (if l then d else c)⟩
def key (u : Gate) :=
  (u.low false).toNat+2*(u.low true).toNat+4*(u.high false false).toNat+
    8*(u.high true false).toNat+16*(u.high false true).toNat+32*(u.high true true).toNat

def cmd (k : Nat) : Cmd := ⟨k.testBit 2,k.testBit 1,k.testBit 0⟩
def route (k : Nat) (p : Stream) :=
  if k<64 then input (cmd (k/8)) (input (cmd (k%8)) p)
  else pulse (decide (k=64)) p
def change (k : Nat) (r : Reg) :=
  if k<64 then action (cmd (k%8)) (action (cmd (k/8)) r)
  else result (decide (k=64)) r

/-- Entries 0..63 pair two ordinary commands. Entries 64 and 65 use
    the alternative decrement and low-clear routes. -/
def scripts : List (Nat × Nat × Nat) := [
  (0,0,0), (36,38,36), (36,38,38), (0,0,2),
  (33,9,9), (36,36,64), (36,38,60), (33,9,11),
  (45,47,33), (45,45,60), (45,45,62), (45,47,35),
  (45,61,65), (45,45,61), (45,45,63), (45,65,14),
  (9,9,9), (36,36,38), (36,36,36), (9,9,11),
  (36,52,12), (36,38,54), (36,38,52), (36,52,14),
  (47,64,65), (45,63,64), (45,47,64), (64,65,14),
  (45,47,12), (45,47,55), (45,47,53), (45,47,14),
  (45,45,57), (45,47,36), (45,47,38), (45,45,59),
  (45,64,65), (45,45,64), (45,61,64), (64,65,11),
  (36,38,33), (36,36,52), (36,36,54), (36,38,35),
  (9,9,12), (36,36,53), (36,36,55), (9,9,14),
  (45,45,65), (45,45,47), (45,45,45), (45,65,11),
  (45,60,12), (45,60,55), (45,60,53), (45,60,14),
  (33,9,12), (36,55,53), (36,38,64), (33,9,14),
  (0,0,4), (36,38,55), (36,38,53), (0,0,6)]

def compile (a : Gate) := scripts[key a]?.getD (0,0,0)
def simulate (a : Gate) (r : Reg) :=
  let v := compile a
  change v.2.2 (change v.2.1 (change v.1 r))
def drive (a : Gate) (p : Stream) :=
  let v := compile a
  route v.1 (route v.2.1 (route v.2.2 p))

theorem correct (u : Gate) (r : Reg) : simulate u r=apply u r := by
  have h : ∀a b c d e f l s,simulate (gate a b c d e f) ⟨l,s⟩=
      apply (gate a b c d e f) ⟨l,s⟩ := by
    intro a b;cases a <;> cases b <;> decide +kernel
  have z : gate (u.low false) (u.low true) (u.high false false) (u.high true false)
      (u.high false true) (u.high true true)=u := by
    apply Gate.mk.injEq _ _ _ _ |>.mpr
    constructor
    · funext i;cases i <;> rfl
    · funext i j;cases i <;> cases j <;> rfl
  rw [←z]
  exact h _ _ _ _ _ _ _ _

variable {x : Row} {t k : Nat} {j : Int} {p : Stream} {r : Reg} {a : Gate}

theorem Slot.route (g : Slot x t j (Quad.route k p) r) :
    Slot x (t+28) (j+12) p (change k r) := by
  rw [Quad.route] at g
  rw [change]
  split
  next h =>
    rw [if_pos h] at g
    rw [show t+28=t+14+14 by omega,show j+12=j+6+6 by omega]
    exact g.next.next
  next h =>
    rw [if_neg h] at g
    exact g.alternate

theorem Slot.gate (g : Slot x t j (drive a p) r) :
    Slot x (t+84) (j+36) p (apply a r) := by
  rw [drive] at g
  rw [←correct,simulate,show t+84=t+28+28+28 by omega,show j+36=j+12+12+12 by omega]
  exact g.route.route.route

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
