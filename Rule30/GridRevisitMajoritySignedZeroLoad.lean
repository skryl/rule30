import Rule30.GridRevisitMajoritySignedZeroMemory

/-!
A loading formula independent of every signed input. The memory
at the first comparison can be prescribed ahead of time. The only
inputs to the prewinding history are the program length, the
arithmetic mode and the low operand.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Crystal
open Layout (slots flag)
open HiddenTile.Fir (view view_run)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option Elab.async false

def earlyTime (m : Nat) := 28+168*m
def firstSix (a d : Bool) := walk (start false) (state a false false d).testBit 4
def before (m : Nat) (a d : Bool) :=
  walk ((stack (3+14*m)).take (earlyTime m)) (pre a false d).testBit 4
def path (m : Nat) (a v : Bool) :=
  let d := v ^^ (a && digit m)
  firstSix a d ++ before m a d
def preload (m : Nat) (a v : Bool) (s : Tape) :=
  Repeat.unscan (path m a v) s

variable {p : List Op} {u : Input} {a v b d : Bool} {s x : Tape} {n m i j : Nat}

private theorem final (g : Window x n 4 (pre a false d).testBit)
    (e : Future x n (start b).reverse) :
    trace (steps x 6) (n+4) 6=firstSix a d := by
  have z := go g e
  rw [Future,List.length_reverse,List.reverse_reverse,show (start b).length=6 by cases b <;> rfl] at e
  rw [Profile.step,e,Profile.cover (x:=drop (steps x 6) n) (y:=(state a b false d).testBit) z]
  cases a <;> cases b <;> cases d <;> decide +kernel

private theorem take (e : Distance x n (3+14*m)) :
    trace (steps x (12*(3+14*m))) n (earlyTime m)=
      (stack (3+14*m)).take (earlyTime m) := by
  rw [Distance] at e
  rw [stack,←e,show 12*(3+14*m)=earlyTime m+8 by unfold earlyTime;omega,Profile.join,
    List.take_append_of_le_length (by rw [Counter.size];omega),
    List.take_of_length_le (by rw [Counter.size];omega)]

theorem independent (h : Safe p u 0) (a v : Bool) :
    trace (arm p u a v) (Script.port p.length+4) (turnTime p 0)=path p.length a v := by
  obtain ⟨r,f⟩ := safe h a v
  have z := load f r.pulses.split.1
  have g := final z (face r.delay)
  have y := take r.pulses.split.1
  have k := Profile.cover (x:=drop _ _) (y:=(pre a false (modified p a v)).testBit) z
  rw [arm,show 8+turnTime p 0=12*(3+14*p.length)+6 by unfold turnTime Script.date;omega,
    steps_add,show turnTime p 0=6+earlyTime p.length by unfold turnTime Script.date earlyTime;omega,
    Profile.join,g,reverse_cancel,Profile.step _ _ _ 4,y,k]
  rfl

theorem traceAt (h : Safe p u 0) (a v : Bool) (s : Tape) :
    trace (steps (image p u a v s) (turnTime p 0)) (Script.port p.length+4) (turnTime p 0)=
      path p.length a v := by
  refine (same (y:=arm p u a v) ?_ _).trans (independent h a v)
  intro i l
  have d := ray h a v s (turnTime p 0) l
  have f := congrFun (run_eq (image p u a v s) (turnTime p 0)) i
  rw [atTime,Cascade.frame] at f
  rw [board,view_run,HiddenTile.Fir.view] at d
  rw [←f,arm,←d]
  congr 1
  omega

theorem rawMemory (h : Safe p u 0) (a v : Bool) (s : Tape) :
    drop (memory (startAt p u a v s) 0) 1=fillTrace (path p.length a v) s := by
  have r : drop (image p u a v s) (Script.port p.length+4)=s := by
    rw [Rec.split,image,Rec.tail,Rec.tail]
  have e := Repeat.before (image p u a v s) (Script.port p.length+4) (turnTime p 0)
  rw [traceAt h,r] at e
  rw [←e]
  funext k
  have q := congrFun (run_eq (image p u a v s) (turnTime p 0)) (Script.port p.length+4+k)
  rw [atTime,Cascade.frame] at q
  have g := Script.size p.length
  rw [drop,memory,Nat.mul_zero,Rule30.run,startAt,atSlot,board,view_run,HiddenTile.Fir.view,drop,←q]
  congr 1
  unfold turnTime
  omega

theorem loaded (h : Safe p u 0) (a v : Bool) (s : Tape) :
    drop (memory (startAt p u a v (preload p.length a v s)) 0) 1=s := by
  rw [rawMemory h,preload,Repeat.packed]

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
