import Rule30.CompassQueueFlareAnswer
import Rule30.ForwardLoomFeedCode

/-! Certify a physical switch input from one packed eastern row.
The low cells must remain on the same plate until the handoff. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open ForwardLoom.Toggle (Clear plain)
open ForwardLoom.Feed (Ready)
open Fast (Top)
open Center.Reverse (word)

def phase (d : Nat) : Int := 124-39*↑d
def nextWord (d y : Nat) := Watched.tick (bit (phase d-1)) y
def agrees (d y : Nat) := y.testBit 0==bit (phase d)

def check (f : Nat → Bool) : Nat → Nat → Bool
  | 0,y => f y
  | d+1,y => agrees (d+1) y && check f d (nextWord (d+1) y)

def after : Nat → Nat → Nat → Nat
  | _,0,y => y
  | d,t+1,y => after (d-1) t (nextWord d y)

structure Source (x : Row) (d y : Nat) : Prop where
  low : Base x 8 (phase d)
  high : Top x 8 y

variable {x : Row} {d y t : Nat}

theorem Source.clear (h : Source x d y) (a : agrees d y=true) : Clear x d := by
  intro i hi
  rcases show i<8 ∨ i=(8:Int) by omega with l|rfl
  · rw [h.low i l,plain]
    apply same
    unfold phase
    omega
  have e := h.high 0
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [e,show y.testBit 0=bit (phase d) from beq_iff_eq.mp a,plain]
  apply same
  unfold phase
  omega

theorem Source.step (h : Source x (d+1) y) (a : agrees (d+1) y=true) :
    Source (Rule30.step x) d (nextWord (d+1) y) := by
  have e := h.high 0
  rw [Int.natCast_zero,Int.add_zero] at e
  constructor
  · have b := h.low.next (d:=false) (.inr (.inr (e.trans (beq_iff_eq.mp a))))
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show phase (d+1)+39=phase d by unfold phase;omega] at b
    exact b
  intro i
  rw [nextWord]
  cases i with
  | zero =>
    rw [Rule30.step,Watched.tick_zero,Int.natCast_zero,Int.add_zero,h.low _ (by omega),
      show phase (d+1)+(8-1-8)=phase (d+1)-1 by omega,e,
      show (8:Int)+1=8+↑(1:Nat) by omega,h.high 1]
  | succ i =>
    rw [Rule30.step,Watched.tick_next,show (8:Int)+↑(i+1:Nat)-1=8+↑i by omega,
      show (8:Int)+↑(i+1:Nat)+1=8+↑(i+2:Nat) by omega,h.high i,h.high (i+1),h.high (i+2)]

theorem Source.advance {f : Nat → Bool} (h : Source x d y) (a : check f d y=true) (l : t≤d) :
    Source (run x t) (d-t) (after d t y) := by
  induction t generalizing d x y with
  | zero => exact h
  | succ t ih =>
    cases d
    · omega
    rename_i d
    rw [check,Bool.and_eq_true] at a
    rw [after,show d+1-1=d by omega,show d+1-(t+1)=d-t by omega,Nat.add_comm t 1,run_add]
    exact ih (h.step a.1) a.2 (by omega)

def finalWord (b : Bool) := fun y : Nat => y%1024==(if b then 49 else 429)

theorem Source.ready (b : Bool) (h : Source x d y) (a : check (finalWord b) d y=true) :
    Ready x d (ForwardLoom.Feed.state b) := by
  induction d generalizing x y with
  | zero =>
    refine ⟨fun _ l => False.elim (by omega),h.low,?_⟩
    have s := Rounds.packed h.high 10
    rw [check,finalWord,beq_iff_eq] at a
    change (ForwardLoom.Switch.mask (ForwardLoom.Feed.state b)).testBit (word x 8 10)=true
    rw [s,show 2^10=1024 from rfl,a]
    cases b <;> decide +kernel
  | succ d ih =>
    rw [check,Bool.and_eq_true] at a
    obtain ⟨g,r⟩ := ih (h.step a.1) a.2
    constructor
    · intro i hi
      cases i
      · exact h.clear a.1
      rename_i i
      rw [Nat.add_comm,run_add,show d+1-(1+i)=d-i by omega]
      exact g i (by omega)
    rw [Nat.add_comm,run_add]
    exact r

theorem Source.flip (h : Source x d y) (i : Nat) :
    Source (Copy.flip x (8+↑i)) d (y ^^^ 2^i) := by
  constructor
  · intro j l
    rw [Copy.flip,if_neg (by omega)]
    exact h.low j l
  intro j
  rw [Copy.flip,Nat.testBit_xor,Nat.testBit_two_pow,h.high]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
