import Rule30.BobbinRelayRailTwentyThreeParallelFieldLoop

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One changed comparison bit in any round of the loop changes
the next carry. The diagnostic prediction covers every later
visit, including the next turn through this same comparison.
-/

namespace Field.Machine.Loop
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

theorem assign {x : Tape} {n : Nat} {c : Bool} (hn : 2≤n) (h : Ready x n c) (v : Bool) :
    Ready (steps (RingScan.replace (steps x 549) (n+800) v) 39) (n+872) (!v) := by
  obtain ⟨p,d⟩ := middle hn h
  have g := Select.diagnostic (by omega) p d v
  rw [show 549=540+9 by decide,steps_add]
  exact ⟨g.1,g.2⟩

def intervention (c : Bool) (j : Nat) (v : Bool) :=
  Rec.trial (row (input program c)) (588*j+549) (-267-284*↑j) v

theorem assigned (c : Bool) (j : Nat) (v : Bool) (k : Nat) :
    Rule30.run (intervention c j v) (588*(k+1)) (-267-284*↑(j+1+k:Nat))=toggle (!v) k := by
  have y := assign (by omega) (turns (by decide) (boot c) j) v
  rw [←steps_add] at y
  have z := signal (by omega) (turns (by omega) y k)
  rw [←steps_add,←steps_add,show 39+(588*k+549)=588*(k+1) by omega] at z
  have p := Rec.placed (input program c) (16+872*j+800) (588*j+549) v
    (588*j+549+588*(k+1)) (16+872*j+872+872*k+800) (by omega)
  rw [show 588*j+549+588*(k+1)-(588*j+549)=588*(k+1) by omega,Rec.edited,run_eq,run_eq,
    show ↑(588*j+549:Nat)-↑(16+872*j+800:Nat)=(-267:Int)-284*↑j by omega,
    show ↑(588*j+549+588*(k+1):Nat)-↑(16+872*j+872+872*k+800:Nat)=
      (-267:Int)-284*↑(j+1+k:Nat) by omega] at p
  exact p.symm.trans z

theorem propagate (b : Bool) (k : Nat) : toggle (!b) k=(!toggle b k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [toggle,toggle,ih]

theorem combine (c : Bool) (j k : Nat) :
    toggle c (j+k)=toggle (toggle c j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,toggle,ih,toggle]

theorem flipped (c : Bool) (j k : Nat) :
    Rule30.run (intervention c j (!toggle c j)) (588*(k+1)) (-267-284*↑(j+1+k:Nat))=
      (!Rule30.run (row (input program c)) (588*(j+1+k)+549) (-267-284*↑(j+1+k:Nat))) := by
  rw [assigned,report,combine c (j+1) k,show toggle c (j+1)=(!toggle c j) from rfl,propagate (toggle c j),Bool.not_not,
    Bool.not_not]

end Field.Machine.Loop

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
