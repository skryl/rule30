import Rule30.BobbinRelayRailTwentyThreeParallelFieldSaturateTrial

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A literal finite launch. The first sixteen bits set the carry.
Each twenty-bit record adds one incoming pulse. A fixed 292-bit
command and five data bits follow. Nothing needs to be calculated
from intermediate values to set up this row.
-/

namespace Field.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def records : Nat → Tape → Tape
  | 0,s => s
  | i+1,s => prefixTape [true] (records i s)

def base (q : Phase4) (b : Bool) (s : Tape) := Rec.concat (coded q b).testBit 5 s
def seed (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :=
  Rec.concat (Field.head true).testBit 16 (records i (prefixTape gate (base q b s)))
def cut (i : Nat) := 16+20*i
def start (q : Phase4) (b : Bool) (s : Tape) := fillTrace (stack 17) (base q b s)

variable {x s : Tape} {n i j : Nat} {q : Phase4} {b : Bool}

theorem preload (k : Nat) (hn : 2≤n) (h : Running x n j true)
    (d : drop x n=records k s) :
    Running x (n+20*k) (j+k) true ∧ drop x (n+20*k)=s := by
  induction k generalizing n j with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    have p := elapsed (w:=[true]) (c:=true) (b:=true) (k:=1) (s:=records k s)
      Link.e94 hn h d
    have e : drop x (n+20)=records k s := endStock (w:=[true]) d
    rw [show n+20*(k+1)=n+20+20*k by omega,show j+(k+1)=j+1+k by omega]
    exact ih (by omega) p e

theorem prepared (q : Phase4) (b : Bool) (s : Tape) :
    Stores (start q b s) (phase q 17) b := by
  have d : Stores (base q b s) q b := fun k l => if_pos l
  exact d.turns 17

theorem arrival (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    Running (seed i q b s) (cut i) i true ∧
    drop (seed i q b s) (cut i)=prefixTape gate (base q b s) := by
  have t : Window (seed i q b s) 0 (14+2) (Field.head true).testBit := by
    intro k l
    rw [Nat.zero_add]
    exact if_pos l
  have h : Running (seed i q b s) 16 0 true :=
    ⟨rfl,⟨Live.fits_ok t (by decide +kernel)⟩⟩
  have r := preload i (s:=prefixTape gate (base q b s)) (by decide) h (Rec.tail _ _ _)
  rw [Nat.zero_add] at r
  exact r

theorem boot (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    Running (seed i q b s) (cut i) i true ∧
    drop (seed i q b s) (cut i)=install (start q b s) := by
  rw [install,start,reserve,Repeat.unpacked]
  exact arrival i q b s

theorem raw (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    drop (seed i q b s) (cut i+292)=base q b s :=
  endStock (w:=gate) (arrival i q b s).2

theorem untouched (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    drop (seed i q b s) (cut i+297)=s := by
  rw [show cut i+297=cut i+292+5 by omega,Rec.split,raw,base,Rec.tail]

theorem pin (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    seed i q b s (cut i+296)=(b ^^ (q.val==3)) := by
  change drop (seed i q b s) (cut i+292) 4=_
  rw [raw,base,Rec.concat,if_pos (by decide)]
  decide +revert +kernel

theorem mod4 (i : Nat) (q : Phase4) : ((phase (phase q 17) i).val==1)=(i%4==(q.val+2)%4) := by
  apply Bool.eq_iff_iff.mpr
  simp only [phase,beq_iff_eq]
  omega

theorem resultBit (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    Rule30.run (row (seed i q b s)) (216+12*i) (-96-8*↑i)=(b ^^ (i%4==(q.val+2)%4)) := by
  obtain ⟨h,d⟩ := boot i q b s
  have f := write (by unfold cut;omega) h d (prepared q b s)
  dsimp only at f
  rw [mod4,show ↑(216+12*i:Nat)-↑(cut i+296:Nat)=(-96:Int)-8*↑i by unfold cut;omega] at f
  exact f

theorem switched (i : Nat) (q : Phase4) (b : Bool) (s : Tape) :
    Rule30.run (trial (seed i q b s) (cut i) i) 6 (-96-8*↑i)=(!(b ^^ (i%4==(q.val+2)%4))) := by
  obtain ⟨h,d⟩ := boot i q b s
  have f := changed (by unfold cut;omega) h d (prepared q b s)
  dsimp only at f
  rw [show ↑(216+12*i:Nat)-↑(cut i+296:Nat)=(-96:Int)-8*↑i by unfold cut;omega,resultBit] at f
  exact f

end Field.Saturate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
