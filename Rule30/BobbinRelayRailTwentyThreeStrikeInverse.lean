import Rule30.BobbinRelayRailTwentyThreeStrikePins

/-! A constructive inverse for the primary operands. To recover coordinate i one needs the first i+1 sampled cells and the tick. The inverse can be expensive and is a mathematical reader, not an operation performed by the physical head. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def fill (k t : Nat) (s : Data) : Nat → Data
  | 0 => fun _ => false
  | n+1 =>
    let a := fill k t s n
    ArrayBit.set a n (s n ^^ mask k t a n)

def undo (k t : Nat) (s : Data) : Data := fun i => fill k t s (i+1) i

variable {k i j n t : Nat} {a b s : Data}

theorem fixed (k t : Nat) (s : Data) (l : i<n) :
    fill k t s n i=undo k t s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n
    · subst n; rfl
    rw [fill,ArrayBit.set,if_neg e]
    exact ih (by omega)

theorem inverseStep (k t : Nat) (s : Data) (i : Nat) :
    undo k t s i=(s i ^^ mask k t (undo k t s) i) := by
  have h := triangular k t (i:=i) (a:=fill k t s i) (b:=undo k t s) (fun _ e => fixed k t s e)
  rw [←h,undo,fill,ArrayBit.set,if_pos rfl]

theorem right (k t : Nat) (s : Data) : pins k t (undo k t s)=s := by
  funext i
  rw [formula,inverseStep]
  exact (show ∀p q : Bool,((p ^^ q) ^^ q)=p by decide) _ _

theorem left (k t : Nat) (a : Data) : undo k t (pins k t a)=a := by
  funext i
  have e := right k t (pins k t a)
  exact reflect (n:=i+1) (a:=undo k t (pins k t a)) (b:=a) k t
    (fun j _ => congrFun e j) i (Nat.lt_succ_self _)

theorem inversePrefix (k t : Nat) (h : ∀j<n,a j=b j) :
    ∀j<n,undo k t a j=undo k t b j :=
  reflect k t (fun j l => by rw [right,right,h j l])

def gate (k t : Nat) (s : Data) (i : Nat) :=
  toggle (active k (undo k t s)) i t

theorem feed (k t : Nat) (a : Data) (i : Nat) :
    pins k (t+1) a i=(pins k t a i ^^ gate k t (pins k t a) i) := by
  rw [gate,left,stepPins]

theorem earlier (k t : Nat) (h : ∀j<i,a j=b j) : gate k t a i=gate k t b i := by
  rw [gate,gate,toggle,toggle,independent t (activated k (inversePrefix k t h))]

theorem stableGate (k t : Nat) (a b : Data) (h : ∀j<i,pins k t a j=pins k t b j) :
    toggle (active k a) i t=toggle (active k b) i t := by
  rw [toggle,toggle,independent t (activated k (reflect k t h))]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
