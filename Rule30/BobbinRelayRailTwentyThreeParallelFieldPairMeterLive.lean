import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterPath

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All 162 command records. A key is a direction and an arbitrary function of the two old register bits. Its values 0, 1 and 2 encode subtraction, hold and addition. A command needs neither the old bits nor the count in the stock.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

structure Key where
  clockwise : Bool
  select : Bits → Fin 3

def Key.index (a : Key) :=
  (a.select (false,false)).val+3*(a.select (false,true)).val+
  9*(a.select (true,false)).val+27*(a.select (true,true)).val+81*a.clockwise.toNat

def Key.move (a : Key) : Table := spin a.clockwise
def Key.word (a : Key) := instruction (recipe a.index)
def Key.gain (a : Key) (p : Bits) := 100+(a.select p).val
def Key.ok (a : Key) (p : Bits) (i : Nat) := 1≤i+(a.select p).val
def Key.update (a : Key) (p : Bits) (i : Nat) := i+(a.select p).val-1

theorem Key.range (a : Key) : a.index<162 ∧ decide (81≤a.index)=a.clockwise := by
  unfold Key.index
  cases a.clockwise <;> simp <;> omega

theorem Key.subscript (a : Key) (p : Bits) : checksum a.index p=a.gain p := by
  obtain ⟨b,h⟩ := p
  unfold checksum Key.gain Key.index digit
  cases b <;> cases h <;> simp <;> omega

theorem Key.footprint (a : Key) : width a.word=1854 :=
  (Meter.footprint _).trans (checked ⟨_,a.range.1⟩).1

theorem Key.action (a : Key) (p : Bits) :
    Works (label p) (label (a.move p)) a.word (a.gain p) := by
  obtain ⟨m,e⟩ := (checked ⟨_,a.range.1⟩).2 p.1 p.2
  dsimp only at m e
  rw [a.range.2] at m
  rw [a.subscript] at e
  rw [Key.move,←m,←e]
  exact certified _ _

structure State (x : Tape) (n i : Nat) (p : Bits) : Prop where
  initial : Distance x n i
  launch : Mark (steps x (12*i)) n (label p)

variable {x s : Tape} {n i j k : Nat} {p : Bits}

theorem State.delay (h : State x n (i+j) p) :
    State (steps x (12*i)) n j p := by
  refine ⟨h.initial.split.2,?_⟩
  rw [←steps_add,←Nat.mul_add]
  exact h.launch

theorem State.through {u : List Bool} {q : Bits} (f : Works (label p) (label q) u k)
    (hn : 2≤n) (h : State x n i p) (d : drop x n=prefixTape u s) :
    State x (n+width u) (i+k) q := by
  have t : drop (steps x (12*i)) n=prefixTape u (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=_ from h.initial,d]
    exact shiftStock _ _ _
  obtain ⟨g,y⟩ := packet f hn h.launch t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,across h.initial t,Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

theorem Key.raw (a : Key) (hn : 2≤n) (h : State x n i p)
    (d : drop x n=prefixTape a.word s) :
    State x (n+1854) (i+a.gain p) (a.move p) := by
  have e := h.through (a.action p) hn d
  rw [a.footprint] at e
  exact e

def Key.load (a : Key) (s : Tape) := prefixTape a.word (reserve 101 s)

theorem Key.step (a : Key) (hn : 2≤n) (h : State x n i p)
    (d : drop x n=a.load s) (l : a.ok p i) :
    State (steps x 1212) (n+1854) (a.update p i) (a.move p) ∧
    drop (steps x 1212) (n+1854)=s := by
  have g := a.raw hn h d
  rw [show i+a.gain p=101+a.update p i by unfold Key.gain Key.update;unfold Key.ok at l;omega] at g
  refine ⟨g.delay,?_⟩
  have t : drop x (n+width a.word)=reserve 101 s := endStock d
  rw [a.footprint] at t
  have r : trace (steps x 1212) (n+1854) 1212=stack 101 := g.initial.split.1
  rw [Repeat.before,r,t,reserve,Repeat.packed]

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
