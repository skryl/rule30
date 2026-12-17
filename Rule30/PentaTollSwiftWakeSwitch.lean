import Rule30.PentaTollSwiftWakeLineCapacity

/-!
A stationary incrementer with an isolated carry switch. Each digit
uses three turns. A switch packet stores its incoming carry at site
7, its only varying cell. The next packet presents the two outputs
at sites 3 and 5 on the same tick. The third packet receives both
and returns a new switch. A final zero digit exposes the overflow
as the last sum. The repeating tail keeps using that generated bit.

The table of western commands depends on the literal input digits.
In particular it is identical for both settings of the switch.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Chart (Pair)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def carry (c : Bool) (w : List Bool) (j : Nat) := c && Line.carry w j
def sum (c : Bool) (w : List Bool) (j : Nat) := carry c w j ^^ Line.bit w j
def high (c : Bool) (w : List Bool) := carry c w w.length
def finish (w : List Bool) := 3*(w.length+1)
def time (j : Nat) := 208611*j

theorem start (c : Bool) (w : List Bool) : carry c w 0=c := by simp [carry,Line.carry]

theorem step (c : Bool) (w : List Bool) (j : Nat) :
    carry c w (j+1)=(carry c w j && Line.bit w j) := by
  rw [carry,Line.carry,carry,Bool.and_assoc]

theorem last (c : Bool) (w : List Bool) : sum c w w.length=high c w := by
  simp [sum,high,Line.bit,List.getElem?_eq_none (Nat.le_refl w.length)]

def latch (c : Bool) := Key.last.addr (!c,true)
def add (c b : Bool) := Key.last.addr (!c,!b)
def take (c b : Bool) := Key.burst.addr (!(c && b),c ^^ b)
def phase (w : List Bool) (k : Nat) := decide ((k-finish w)%2=1)

def state (c : Bool) (w : List Bool) (k : Nat) : Five.State :=
  if k<finish w then
    let j := k/3
    let q := carry c w j
    if k%3=0 then latch q
    else if k%3=1 then add q (Line.bit w j)
    else take q (Line.bit w j)
  else Key.burst.addr (phase w k,high c w)

def loadDigit (b : Bool) (p : Pair) := Key.last.addr (p.1,!b)
def plus (p : Pair) := Key.burst.addr (p.1 || p.2,p.1 ^^ p.2)
def back (p : Pair) := Key.last.addr (p.1,true)
def enable (p : Pair) := Key.burst.addr (false,p.2)
def pulse (p : Pair) := Key.burst.addr (!p.1,p.2)

def program (w : List Bool) : Toll.Program := fun k =>
  if k<finish w then
    if k%3=0 then Key.last.slot (loadDigit (Line.bit w (k/3)))
    else if k%3=1 then Key.last.slot plus
    else if k+1<finish w then Key.burst.slot back
    else Key.burst.slot enable
  else Key.burst.slot pulse

def row (c : Bool) (w : List Bool) := Toll.row (program w) (latch c)

theorem relay (c : Bool) (w : List Bool) (j : Nat) (l : j≤w.length) :
    state c w (3*j)=latch (carry c w j) := by
  rw [state,if_pos (by unfold finish;omega)]
  simp [show 3*j/3=j by omega,show 3*j%3=0 by omega]

theorem adder (c : Bool) (w : List Bool) (j : Nat) (l : j≤w.length) :
    state c w (3*j+1)=add (carry c w j) (Line.bit w j) := by
  rw [state,if_pos (by unfold finish;omega)]
  simp [show (3*j+1)/3=j by omega,show (3*j+1)%3=1 by omega]

theorem receiver (c : Bool) (w : List Bool) (j : Nat) (l : j≤w.length) :
    state c w (3*j+2)=Key.burst.addr (!carry c w (j+1),sum c w j) := by
  rw [state,if_pos (by unfold finish;omega)]
  simp [show (3*j+2)/3=j by omega,show (3*j+2)%3=2 by omega,take,step,sum]

theorem active (c : Bool) (w : List Bool) (k : Nat) (l : finish w≤k) :
    state c w k=Key.burst.addr (phase w k,high c w) := by
  rw [state,if_neg (by omega)]

theorem toggle (w : List Bool) (k : Nat) (l : finish w≤k) :
    phase w (k+1)=(!phase w k) := by
  unfold phase
  by_cases h : (k-finish w)%2=1
  · simp [h,show (k+1-finish w)%2≠1 by omega]
  simp [h,show (k+1-finish w)%2=1 by omega]

theorem runs (c : Bool) (w : List Bool) : Toll.Runs (program w) 0 (state c w) := by
  intro k
  rw [Nat.zero_add]
  by_cases l : k<finish w
  · obtain ⟨j,e⟩ : ∃ j,k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    have width : j≤w.length := by unfold finish at l;omega
    rcases e with rfl|rfl|rfl
    · rw [relay _ _ _ width,adder _ _ _ width,program,if_pos l,if_pos (by omega),
        show 3*j/3=j by omega]
      exact Key.last.carries _ (!carry c w j,true)
    · rw [adder _ _ _ width,show 3*j+1+1=3*j+2 by omega,receiver _ _ _ width,
        program,if_pos l,if_neg (by omega),if_pos (by omega)]
      have e : plus (!carry c w j,!Line.bit w j)=Key.burst.addr (!carry c w (j+1),sum c w j) := by
        rw [step,sum]
        cases carry c w j <;> cases Line.bit w j <;> rfl
      rw [←e]
      exact Key.last.carries _ _
    rw [receiver _ _ _ width,program,if_pos l,if_neg (by omega),if_neg (by omega)]
    by_cases a : j<w.length
    · rw [if_pos (by unfold finish;omega),show 3*j+2+1=3*(j+1) by omega,
        relay _ _ _ (by omega)]
      exact Key.burst.carries back _
    have g : j=w.length := by omega
    rw [if_neg (by unfold finish;omega),active _ _ _ (by unfold finish;omega),
        show phase w (3*j+2+1)=false by unfold phase finish;simp [show 3*j+2+1-3*(w.length+1)=0 by omega],
        g,last]
    exact Key.burst.carries enable _
  rw [active _ _ _ (by omega),active _ _ _ (by omega),toggle _ _ (by omega),program,if_neg l]
  exact Key.burst.carries pulse _

theorem periodic (w : List Bool) (k : Nat) (l : finish w≤k) :
    Toll.Repeats (program w) k 1 := by
  refine ⟨by decide,fun i e => ?_⟩
  rw [program,if_neg (by omega),program,if_neg (by omega)]

theorem placed (c : Bool) (w : List Bool) : state c w 0=latch c := by
  exact (relay c w 0 (by omega)).trans (congrArg latch (start c w))

def Ready (x : Row) (c : Bool) (w : List Bool) :=
  Toll.Ready x (program w) 0 (state c w 0)

theorem seeded (c : Bool) (w : List Bool) : Ready (row c w) c w := by
  rw [Ready,placed]
  exact Toll.seed _ _

theorem turn {x : Row} {c : Bool} {w : List Bool} (h : Ready x c w) (k : Nat) :
    Toll.Ready (run x (69537*k)) (program w) k (state c w k) := by
  have e := Toll.Ready.after h (runs c w) k
  rwa [Nat.zero_add] at e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
