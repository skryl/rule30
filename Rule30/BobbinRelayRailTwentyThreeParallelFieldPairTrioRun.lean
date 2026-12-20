import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioPath

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A one-site command performs a full permutation on a three-state
register. The longer record also writes one pulse determined by
the new state. Both records preserve every incoming pulse.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

def pins : Mode → Bits
  | 0 => (false,false)
  | 1 => (false,true)
  | _ => (true,false)

abbrev State (x : Tape) (n i : Nat) (a : Mode) := Meter.State x n i (pins a)

theorem representation (a : Mode) : label (pins a)=token a := by decide +revert +kernel

def record (c b : Bool) := if c then counted b else load b
def width (c : Bool) : Nat := if c then 260 else 212
def rate (c : Bool) : Nat := if c then 14 else 12
def output (c b : Bool) (a : Mode) := change (b ^^ c) a
def gain (c : Bool) (a : Mode) : Nat := if c then price a else 0

theorem action (c b : Bool) (a : Mode) :
    Panel (token a) (token (output c b a)) (record c b) (width c)
      (rate c+gain c (output c b a)) := by
  cases c
  · simpa only [output,Bool.xor_false] using route b a
  · simpa only [output,Bool.xor_true] using countRoute b a

variable {a : Mode} {c : Bool}

theorem advance (hn : 2≤n) (h : State x n i a) (d : drop x n=record c b s) :
    State x (n+width c) (i+(rate c+gain c (output c b a))) (output c b a) := by
  have f := action c b a
  have t : drop (steps x (12*i)) n=record c b (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.initial,d,f.shift]
  have u : Mark (steps x (12*i)) n (token a) := by rw [←representation];exact h.launch
  obtain ⟨g,y⟩ := f.issue hn u t
  have e := f.through h.initial t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from e,Nat.add_comm i,←append_train]
  · rw [Nat.mul_add,steps_add,representation]
    exact y

theorem step (hn : 2≤n) (h : State x n i a) (d : drop x n=record c b s) :
    State (steps x (12*rate c)) (n+width c) (i+gain c (output c b a)) (output c b a) ∧
    drop (steps x (12*rate c)) (n+width c)=fillTrace (stack (rate c)) s := by
  have g := advance hn h d
  rw [Nat.add_left_comm i] at g
  have y : trace (steps x (12*rate c)) (n+width c) (12*rate c)=stack (rate c) :=
    g.initial.split.1
  exact ⟨g.delay,by rw [Repeat.before,y,(action c b a).after d]⟩

def slot (c b : Bool) (s : Tape) := record c b (reserve (rate c) s)

theorem resume (hn : 2≤n) (h : State x n i a) (d : drop x n=slot c b s) :
    State (steps x (12*rate c)) (n+width c) (i+gain c (output c b a)) (output c b a) ∧
    drop (steps x (12*rate c)) (n+width c)=s := by
  rw [slot] at d
  have g := step hn h d
  rw [reserve,Repeat.packed] at g
  exact g

def applyWord : List Bool → Mode → Mode
  | [],a => a
  | b::w,a => applyWord w (change b a)

def generator : Fin 6 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [false,false]
  | 4 => [false,true]
  | _ => [true,false]

theorem full (f : Mode → Mode) (h : ∀a b,f a=f b → a=b) :
    ∃j : Fin 6,∀a,applyWord (generator j) a=f a := by
  have w : ∀x y z : Mode,x≠y → x≠z → y≠z →
      [0,1,2,3,4,5].any (fun j => decide (applyWord (generator j) 0=x ∧
        applyWord (generator j) 1=y ∧ applyWord (generator j) 2=z))=true := by decide +kernel
  have q := w (f 0) (f 1) (f 2) (fun r => (by decide : (0:Mode)≠1) (h _ _ r))
    (fun r => (by decide : (0:Mode)≠2) (h _ _ r))
    (fun r => (by decide : (1:Mode)≠2) (h _ _ r))
  obtain ⟨j,_,p⟩ := List.any_eq_true.mp q
  have g := of_decide_eq_true p
  refine ⟨j,fun a => ?_⟩
  have e : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀i : Mode,i=0 ∨ i=1 ∨ i=2) a
  rcases e with rfl|rfl|rfl
  · exact g.1
  · exact g.2.1
  · exact g.2.2

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
