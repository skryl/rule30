import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteMixedRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite number of inverse scans changes the phase of a periodic twenty-cell exterior. Track this phase through every command to put all scripts on one common background.
-/

namespace Field.Write.Mixed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit.Quad.Pulse (writeC)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch (op)

variable {x y s : Tape} {n i j k q t r : Nat} {b c d sub : Bool}

def Clean (x : Tape) (n k : Nat) := drop x n=Ripple.wave (Ripple.wheel k).1

theorem Clean.put (h : Clean x n k) (w : Tape) (m : Nat) :
    Clean (Rec.concat w m x) (m+n) k := by
  rw [Clean,Rec.split,Rec.tail]
  exact h

theorem Clean.field (h : Clean x n k) (w : List Bool) :
    Clean (prefixTape w x) (width w+n) k := by
  rw [Clean,Rec.split,Machine.Finite.later]
  exact h

theorem Clean.scan (h : Clean x n k) (w : Trace) :
    Clean (Repeat.unscan w x) (n+20*w.length) (k+w.length) :=
  Ripple.clear h w

theorem Clean.pulse (h : Clean x n k) (m : Nat) :
    Clean (reserve m x) (n+20*(12*m)) (k+12*m) := by
  have a := h.scan (stack m)
  rw [stack,train_size] at a
  exact a

theorem Clean.resolve (h : Clean x n k) :
    Clean (Resolve.receiver x) (118+(n+20*86)) (k+86) := by
  have g := ((h.pulse 7).field Resolve.finish).scan Resolve.next
  rw [show width Resolve.finish=118 from rfl,show Resolve.next.length=2 from rfl] at g
  simpa only [Nat.add_assoc] using g

theorem Clean.through (h : Clean x n k) (a : Op) :
    Clean (a.load x) (a.size+(n+20*a.ticks)) (k+a.ticks) := by
  cases a with
  | unit sub d =>
    have v := (h.pulse 19).field (Tally.finish sub)
    rw [Tally.span] at v
    have g := (v.put (Write.code d).testBit 34).field [false]
    rw [show width [false]=14 from rfl] at g
    rw [Op.ticks,Op.size,show 336+(n+20*228)=14+(34+(288+(n+20*(12*19)))) by omega]
    exact g
  | short z =>
    have g := (h.resolve.scan (Resolve.prior z)).put (Resolve.key z).testBit 19
    rw [show (Resolve.prior z).length=6 by cases z <;> rfl] at g
    rw [Op.ticks,Op.size,show 137+(n+20*92)=19+(118+(n+20*86)+20*6) by omega,
      show k+92=k+86+6 by omega]
    exact g
  | table f =>
    let a := (Decision.encode f).1
    let z := (Decision.encode f).2
    have g := ((h.resolve.scan (Decision.prior a z)).put
      (Decision.high a z).testBit 17).put (Decision.low a).testBit 14
    have e (u : Decision.Key) (p : Bool) : (Decision.prior u p).length=16 := by
      cases u <;> cases p <;> rfl
    rw [e] at g
    rw [Op.ticks,Op.size,show 149+(n+20*102)=14+(17+(118+(n+20*86)+20*16)) by omega,
      show k+102=k+86+16 by omega]
    exact g
  | gate b c =>
    have g := (((((h.pulse 4).field Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.finish).scan
      Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.prior).scan
      Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.pilot).put
      (Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.header b c).testBit 116).scan
      (Rule30.Grid.Revisit.Visit.Dispatch.idle 8)
    have v := (g.pulse 1).field Select.finish
    rw [show width Select.finish=56 from rfl,
      show width Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.finish=76 from rfl,
      show Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.prior.length=50 from rfl,
      show Rule30.Grid.Revisit.Visit.Quad.Pulse.Switch.pilot.length=46 from rfl,
      show (Rule30.Grid.Revisit.Visit.Dispatch.idle 8).length=8 from rfl] at v
    rw [Op.ticks,Op.size,
      show 248+(n+20*164)=56+(116+(76+(n+20*(12*4))+20*50+20*46)+20*8+20*(12*1)) by omega,
      show k+164=k+12*4+50+46+8+12*1 by omega]
    exact v

theorem Clean.script (h : Clean x n k) (p : Program) :
    Clean (load p x) (widthOf p+(n+20*cost p)) (k+cost p) := by
  induction p with
  | nil => simpa [load,cost,widthOf] using h
  | cons a p ih =>
    rw [cost,widthOf,
      show a.size+widthOf p+(n+20*(a.ticks+cost p))=
        a.size+(widthOf p+(n+20*cost p)+20*a.ticks) by omega,
      show k+(a.ticks+cost p)=k+cost p+a.ticks by omega]
    exact ih.through a

end Field.Write.Mixed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
