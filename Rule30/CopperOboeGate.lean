import Rule30.CopperOboeBoot

/-! The common three-label prefix alternately subtracts one from each register. If X empties first the program reaches a distinguished halt. If Y empties first it enters the supplied program. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def jump {n : Nat} (i : Fin n) : Fin (n+3) := i.succ.succ.succ

def gate (p : Entry) : Entry where
  size := p.size+3
  pc := 0
  code := Fin.cases (.decX (Fin.succ 0) (Fin.succ (Fin.succ 0)))
    (Fin.cases (.decY 0 (jump p.pc)) (Fin.cases .halt fun i => liftCode jump (p.code i)))

theorem passes (p : Entry) : carries p.code (gate p).code jump := fun _ => rfl

theorem strip (p : Entry) (x y r j : Nat) :
    iterateSource (Two.step (gate p).code) ((gate p).start (r+x) (r+y)) (2*r+j)=
    iterateSource (Two.step (gate p).code) ((gate p).start x y) j := by
  induction r with
  | zero => rw [Nat.zero_add,Nat.zero_add,Nat.mul_zero,Nat.zero_add]
  | succ r ih =>
    rw [Nat.succ_add,Nat.succ_add,show 2*(r+1)+j=2*r+j+2 by omega]
    exact ih

theorem decX (p : Entry) (x y : Nat) : ¬Two.stopped (gate p).code ((gate p).start x y) := by
  change Two.Instr.decX (Fin.succ (0 : Fin (p.size+2))) (Fin.succ (Fin.succ 0))≠.halt
  intro z;contradiction

theorem decY (p : Entry) (x y : Nat) :
    ¬Two.stopped (gate p).code (Two.step (gate p).code ((gate p).start (x+1) y)) := by
  change Two.Instr.decY 0 (jump p.pc)≠.halt
  intro z;contradiction

theorem cancel (p : Entry) (x y r : Nat) :
    runs (gate p).code ((gate p).start (r+x) (r+y)) ↔
    runs (gate p).code ((gate p).start x y) := by
  induction r with
  | zero => rw [Nat.zero_add,Nat.zero_add]
  | succ r ih =>
    rw [Nat.succ_add,Nat.succ_add,restart _ (decX _ _ _),restart _ (decY _ _ _)]
    exact ih

theorem stopped (p : Entry) (y r : Nat) :
    Two.stopped (gate p).code
      (iterateSource (Two.step (gate p).code) ((gate p).start r (r+y)) (2*r+1)) := by
  exact (congrArg (Two.stopped (gate p).code) (strip p 0 y r 1)).mpr rfl

theorem resumed (p : Entry) (x r : Nat) :
    runs (gate p).code ((gate p).start (r+(x+1)) r) ↔ runs p.code (p.start x 0) := by
  erw [cancel p (x+1) 0 r,restart _ (decX _ _ _),restart _ (decY _ _ _)]
  exact transfer (passes p) (p.start x 0)

theorem forward (p : Entry) (x r j : Nat) :
    iterateSource (Two.step (gate p).code) ((gate p).start (r+(x+1)) r) (2*r+2+j)=
      lift jump (iterateSource (Two.step p.code) (p.start x 0) j) := by
  erw [Nat.add_assoc,strip p (x+1) 0 r,show 2+j=j+2 by omega]
  exact trajectory (passes p) (p.start x 0) j

end Rule30.Copper.Oboe
