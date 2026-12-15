import Rule30.TwoReachRegisterGate

/-!
An infinite stream of live four-state updates. The left controller
uses the test devices and branch tables alone. Its finite prefixes
serve all four initial states simultaneously, with no state trace.
-/
namespace Rule30.Two.Reach.Register
open Feedback.Control
open Feedback.Five (State Device Held packet)
open Routing.Op (LeftEq Pins)
open Recurrent (frame frame_add)

abbrev Program := Nat → Instruction

def prefixRow (p : Program) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => Dense.load (p i).device.tape (prefixRow p (i+1) n)

def supply (p : Program) (i : Nat) : Row := fun j =>
  prefixRow p i ((-j).toNat/1558+1) j

def input (p : Program) (s : Reg) : Row := fun i =>
  if i<0 then supply p 0 i else if i<8 then (packet (encode s)).testBit i.toNat else false

def Ready (p : Program) (i : Nat) (s : Reg) (x : Row) := Held x (supply p i) (encode s)

def state (p : Program) (s : Reg) : Nat → Reg
  | 0 => s
  | i+1 => (p i).step (state p s i)

def turns (p : Program) : Nat → Nat
  | 0 => 0
  | i+1 => turns p i+(p i).length

def tick (p : Program) (i : Nat) := 13*turns p i
def origin (p : Program) (i : Nat) : Int := -6*turns p i
def cell (p : Program) (s : Reg) (i : Nat) (j : Int) :=
  run (input p s) (tick p i) (origin p i+j)

variable {p : Program} {s : Reg} {i n m : Nat} {x : Row}

private theorem lower (v : Instruction) : 82≤v.device.tape.length := by
  change 82≤v.device.cost
  rw [v.cost]
  unfold Instruction.length
  omega

theorem shares (p : Program) (i : Nat) (h : m≤n) :
    Pins (prefixRow p i n) (1558*m) (prefixRow p i m) := by
  induction m generalizing i n with
  | zero => intro j lo hi;omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prefixRow,prefixRow]
      have a := Dense.pins (p i).device.safe (ih (i+1) (by omega : m≤n))
      have b := lower (p i)
      exact fun j lo hi => a j (by omega) hi

theorem aligned (p : Program) (i n : Nat) :
    Pins (supply p i) (1558*n) (prefixRow p i n) := by
  intro j lo hi
  unfold supply
  rcases Nat.le_total n ((-j).toNat/1558+1) with u|u
  · exact shares p i u _ lo hi
  exact (shares p i u _ (by omega) hi).symm

theorem next (p : Program) (i : Nat) :
    LeftEq (supply p i) (Dense.load (p i).device.tape (supply p (i+1))) := by
  intro j hi
  let n := (-j).toNat/1558+1
  rw [aligned p i (n+1) _ (by unfold n;omega) hi,prefixRow]
  exact (Dense.pins (p i).device.safe (aligned p (i+1) n) j (by unfold n;omega) hi).symm

theorem installed (p : Program) (s : Reg) : Ready p 0 s (input p s) := by
  refine ⟨fun i lo => if_pos lo,?_⟩
  intro j hi
  rw [input,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem Ready.advance (h : Ready p i s x) :
    Ready p (i+1) ((p i).step s) (frame x (p i).length) := by
  have q : (p i).device.Live x (supply p (i+1)) (encode s) :=
    ⟨h.base.trans (next p i),h.data⟩
  have u := (p i).device.run q
  rw [(p i).act,show (p i).device.tape.length=(p i).length from (p i).cost] at u
  exact u

theorem steps (p : Program) (s : Reg) (i : Nat) :
    Ready p i (state p s i) (frame (input p s) (turns p i)) := by
  induction i with
  | zero => rw [turns,state,Recurrent.frame_zero];exact installed p s
  | succ i ih => rw [turns,state,frame_add];exact ih.advance

theorem Ready.bits (a : Ready p i s x) :
    x 7=s.val.testBit 0 ∧ x 4=s.val.testBit 1 ∧ x 5=decide (s≠0) := by
  have h := sites s
  exact ⟨(a.data 7 (by decide)).symm.trans h.1,(a.data 4 (by decide)).symm.trans h.2.1,
    (a.data 5 (by decide)).symm.trans h.2.2⟩

theorem physical (p : Program) (s : Reg) (i : Nat) :
    let u := state p s i
    cell p s i 7=u.val.testBit 0 ∧ cell p s i 4=u.val.testBit 1 ∧
    cell p s i 5=decide (u≠0) := by
  have f (j : Int) : cell p s i j=frame (input p s) (turns p i) j := by
    rw [cell,frame,origin,tick]
    congr 1
    omega
  rw [f,f,f]
  exact (steps p s i).bits

theorem interval (p : Program) (i : Nat) : tick p i+1066≤tick p (i+1) := by
  unfold tick
  rw [turns]
  unfold Instruction.length
  omega

end Rule30.Two.Reach.Register
