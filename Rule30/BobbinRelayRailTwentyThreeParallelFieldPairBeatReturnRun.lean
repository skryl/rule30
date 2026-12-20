import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An arbitrary prescribed waiting index j. The receiver is prepared for that visit independently of the remaining count and both possible values of its arriving marker.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

def rewind : Nat → Tape → Tape
  | 0,s => s
  | j+1,s => Repeat.unscan (Beat.cycle .long).reverse (rewind j s)

def load (j : Nat) (b c : Bool) (s : Tape) :=
  Beat.block .long (rewind j (stock b c s))

theorem forward (j : Nat) (s : Tape) :
    Arithmetic.iterate (Beat.update .long) j (rewind j s)=s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_comm,Arithmetic.iterate_add,show 1+j=j+1 by omega,rewind]
    change Arithmetic.iterate (Beat.update .long) j
      (fillTrace _ (Repeat.unscan _ (rewind j s)))=s
    rw [Repeat.packed,ih]

theorem boot (h : Running x n (8*i) false) (d : drop x n=load j b c s) :
    Beat.Boot .long x n i := ⟨h,fun u l => (congrFun d u).trans (if_pos l)⟩

theorem stage (hn : 2≤n) (h : Running x n (8*i) false) (d : drop x n=load j b c s)
    (l : j≤i) :
    let y := steps x (96*j+13)
    Mark y (n+20) (register (decide (j<i))) ∧ drop y (n+20)=stock b c s := by
  have w := (boot h d).read hn l
  have r := (boot h d).runs hn d l
  rw [forward] at r
  rw [show Beat.emit .long (j==i)=decide (j<i) by
    apply Bool.eq_iff_iff.mpr;simp [Beat.emit];omega] at w
  exact ⟨w.mark,r⟩

theorem contact (hn : 2≤n) (h : Running x n (8*i) false) (d : drop x n=load j b c s)
    (l : j≤i) :
    Contact (steps x (96*j+21)) (n+23) (decide (j<i)) b c (active (decide (j<i)) b c) s := by
  obtain ⟨m,q⟩ := stage hn h d l
  rw [show 96*j+21=96*j+13+8 by omega,steps_add]
  exact arrive (by omega) m q

theorem run (hn : 2≤n) (h : Running x n (8*i) false) (d : drop x n=load j b c s)
    (l : j≤i) :
    let y := steps x (96*j+120)
    let f := active (decide (j<i)) b c
    steps x (96*j+21) (n+23)=f ∧ Running y (n+178) 0 f ∧ drop y (n+178)=s := by
  have g := contact hn h d l
  rw [show 96*j+120=96*j+21+99 by omega,steps_add]
  exact ⟨g.pin,g.receive (by omega)⟩

theorem trial (hn : 2≤n) (h : Running x n (8*i) false) (d : drop x n=load j b c s)
    (l : j≤i) (z : Bool) :
    let y := steps (RingScan.replace (steps x (96*j+21)) (n+23) z) 99
    Running y (n+178) 0 z ∧ drop y (n+178)=s :=
  ((contact hn h d l).assign (by omega) z).receive (by omega)

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
