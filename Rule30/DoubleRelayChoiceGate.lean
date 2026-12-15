import Rule30.DoubleRelayChoiceProgram
import Rule30.TwoFeedbackPad

/-!
A word has two independently supplied unary bits followed by one
identity slot. A single packet chooses which bit to read. After the
choice, its physical output has a complete slot to write the next PC.
-/
namespace Rule30.Two.Choice
open Packet Plan.Packed Recurrent Recurrent.Line Routing.Op
open Feedback.Wall

def code (x y : Nat) : Instruction := (decide (x≠0),decide (y=0))
def keep : Instruction := (false,true)

def words : Nat → Nat → Nat → Feedback.Pad.Letters
  | 0,_,_ => []
  | n+1,x,y => code x y::keep::words n (x-1) (y-1)

theorem size (n x y : Nat) : (words n x y).length=2*n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,List.length_cons,ih];omega

def line (n x y d : Nat) := Feedback.Pad.tape (words n x y) d

def stage (r : Row) (e : Bool) : Row := fun i => run (Far.emit r e) 516 (i-240)
def returned (r : Row) (e f : Bool) := stage (stage r e) f

theorem stage_false (r : Row) : stage r false=frame r 40 := by
  funext i
  rw [stage,Far.emit,if_neg (by decide),← run_add];rfl

theorem returned_false (r : Row) : returned r false false=frame r 80 := by
  rw [returned,stage_false,stage_false,← frame_add]

structure Ready (r : Row) (n x y : Nat) (g : Bool) (d : Nat) : Prop where
  exactSize : n=max x y
  legal : At r (line n x y d) (signal g)
  space : Feedback.Pad.Clear (words n x y) d
  phase : d%8=4

variable {r : Row} {x y n d : Nat} {g : Bool}

theorem Ready.setup (a : Ready r (n+1) x y g d) :
    Setup r (control keep (line n (x-1) (y-1) d)) (code x y) g :=
  a.legal

theorem Ready.half (a : Ready r (n+1) x y g d) (e : Bool) :
    Setup (stage r e) (line n (x-1) (y-1) d) keep (select x y (g ^^ e)) := by
  have h := a.setup.write e
  rw [show choose (code x y) (g ^^ e)=select x y (g ^^ e) by rfl] at h
  exact h

/-- e and f independently flip just the selector and the returned
choice, respectively. The two unary tapes are unchanged by either. -/
theorem Ready.feedback (a : Ready r (n+1) x y g d) (e f : Bool) :
    Ready (returned r e f) n (x-1) (y-1) (select x y (g ^^ e) ^^ f) d := by
  have u := (a.half e).write f
  rw [show choose keep (select x y (g ^^ e) ^^ f)=(select x y (g ^^ e) ^^ f) by
    cases select x y (g ^^ e) ^^ f <;> rfl] at u
  have w := a.space
  rw [words] at w
  exact ⟨by have := a.exactSize;omega,u,w.tail.tail,a.phase⟩

theorem Ready.next (a : Ready r (n+1) x y g d) :
    Ready (frame r 80) n (x-1) (y-1) (select x y g) d := by
  simpa only [Bool.xor_false,returned_false] using a.feedback false false

theorem Ready.command (a : Ready r n x y g d) : Has r (-19) 19 (opcode (code x y)) := by
  cases n with
  | succ n => exact a.setup.command
  | zero =>
    have h := a.exactSize
    obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := ⟨by omega,by omega⟩
    have u : LeftEq r (Line.clock d stripe) := a.legal.base
    have := a.space.long
    rw [show d=(d-1)+1 by omega,Line.clock] at u
    exact (readied safe u).1

private theorem bits (v w : Bool) : (opcode (v,w)).testBit 6=v ∧
    (opcode (v,w)).testBit 8=w := by decide +revert +kernel

theorem Ready.launch (a : Ready r n x y g d) :
    r (-13)=decide (x≠0) ∧ r (-11)=decide (y=0) ∧ r 74=g ∧
    run r 4 72=g := by
  obtain ⟨h,j⟩ := bits (decide (x≠0)) (decide (y=0))
  have p : (word (signal g)).testBit 74=g := by cases g <;> decide
  exact ⟨(a.command 6 (by decide)).symm.trans h,(a.command 8 (by decide)).symm.trans j,
    (a.legal.data 74 (by decide)).symm.trans p,a.legal.output.2⟩

def checkWord (v w g : Bool) := join 1 19 (opcode (v,w)) (word (signal g))

private theorem values (v w g : Bool) :
    let z := checkWord v w g
    (evolve z 5).testBit 5=v ∧ (evolve z 5).testBit 7=w ∧ (evolve z 5).testBit 87=(!g) ∧
    (evolve z 6).testBit 4=v ∧ (evolve z 6).testBit 8=w ∧ (evolve z 6).testBit 87=g ∧
    (evolve z 7).testBit 4=(!v) ∧ (evolve z 7).testBit 10=w ∧ (evolve z 7).testBit 87=(!g) :=
  by decide +revert +kernel

/-- Three raw sites for each of the next three instructions. They
give the incoming unary flags and the selector at every checkpoint. -/
theorem Ready.taps (a : Ready r n x y g d) :
    run r 5 (-9)=decide (x≠0) ∧ run r 5 (-7)=decide (y=0) ∧ run r 5 73=(!g) ∧
    run r 6 (-9)=decide (x≠0) ∧ run r 6 (-5)=decide (y=0) ∧ run r 6 74=g ∧
    run r 7 (-8)=(!decide (x≠0)) ∧ run r 7 (-2)=decide (y=0) ∧ run r 7 75=(!g) := by
  have b := a.command.append a.legal.data
  have p := b.after (m:=100) 5 (by decide)
  have q := b.after (m:=100) 6 (by decide)
  have s := b.after (m:=100) 7 (by decide)
  obtain ⟨i,j,k,l,m,u,v,w,t⟩ := values (decide (x≠0)) (decide (y=0)) g
  exact ⟨(p 5 (by decide)).symm.trans i,(p 7 (by decide)).symm.trans j,
    (p 87 (by decide)).symm.trans k,(q 4 (by decide)).symm.trans l,
    (q 8 (by decide)).symm.trans m,(q 87 (by decide)).symm.trans u,
    (s 4 (by decide)).symm.trans v,(s 10 (by decide)).symm.trans w,
    (s 87 (by decide)).symm.trans t⟩

theorem Ready.choice (a : Ready r (n+1) x y g d) (e f : Bool) :
    Far.emit r e 72=(g ^^ e) ∧
    run (stage r e) 4 72=(if Far.emit r e 72 then r (-11) else r (-13)) ∧
    returned r e f 74=Far.emit (stage r e) f 72 ∧
    returned r e f 74=(select x y (g ^^ e) ^^ f) := by
  have h (u : Row) (v : Bool) : Far.emit u v 72=(run u 4 72 ^^ v) := by
    cases v <;> simp [Far.emit,probe,toggle]
  obtain ⟨p,q,_,k⟩ := a.launch
  have m : run (stage r e) 4 72=select x y (g ^^ e) := (At.output (a.half e)).2
  rw [h,h,p,q,k,m,(a.feedback e f).launch.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Two.Choice
