import Rule30.CompassBellApertureSevenSoundPortTideTurn

/-!
Simultaneous installation for both outcomes, before the input
or command history is known. Each assignment claims one moving
ray at one tick. The next command block starts at least 180
rays farther west.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base interior)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has)
open Rotor.Front.Pair.Compass.Pulse (Word)
open ForwardLoom.Glass (Covers above higher fixed moved)
open Ruler (frame)

def command (i : Nat) := 60*i+1
def address (i : Nat) := 3*command i
def pivot (c : Clock) (i : Nat) := c.tap (address i+1)

/-- The leading zero has already been consumed. The second
twelve-bit group is followed by compensating bits at offsets 23,24. -/
def crest : Word := Chorus.target++[false, false, false, true, true, false, false, true, true, false, false, true, true]++
  List.replicate 35 false
def header (b : Bool) : Word := if b then crest else List.replicate 46 false

def side (k : Nat) := decide (k<39 ∨ (69≤k ∧ k<83))
def delay (k : Nat) := if k<39 then 0 else if k<69 then 39 else k-69
def color (k : Nat) :=
  if k<39 then Chorus.train.testBit (29-k)
  else if k<69 then Chorus.stock.testBit (68-k)
  else if k<83 then lost (k-69) else beatAt (k-69)

def stamp (i : Nat) (b : Bool) := Queue.launch (address i) (header b)
def wait (i P k : Nat) := P*stamp i (side k)+delay k

def setStrip (x : Row) (q : Int) (i P : Nat) : Nat → Row
  | 0 => x
  | n+1 => ForwardLoom.Glass.set (setStrip x q i P n) (q-↑n) (wait i P n) (color n)

theorem keepStrip (x : Row) (q : Int) (i P n : Nat) (j : Int) (l : q+1≤j) :
    setStrip x q i P n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [setStrip,above _ _ _ _ _ (by omega),ih]

theorem readStrip (x : Row) (q : Int) (i P n k : Nat) (h : k<n) :
    frame (setStrip x q i P n) (wait i P k) (q-↑k)=color k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : k=n
    · rw [setStrip,z,ForwardLoom.Glass.fixed]
    rw [setStrip,higher _ _ _ _ _ _ (by omega),ih (by omega)]

def prepared (c : Clock) (i : Nat) := setStrip c.x (pivot c i) i c.P 135

theorem base (c : Clock) (i : Nat) : Base (prepared c i) (pivot c i-134) 47 := by
  intro j h
  unfold prepared
  rw [setStrip,ForwardLoom.Glass.set,if_pos (show j<pivot c i-↑(134:Nat) by omega)]
  rfl

theorem keep (c : Clock) (i : Nat) (j : Int) (l : pivot c i+1≤j) :
    prepared c i j=c.x j := keepStrip _ _ _ _ _ _ l

def Ready (c : Clock) (i : Nat) := ∀ k<135,
  frame c.x (wait i c.P k) (pivot c i-↑k)=color k

theorem level (c : Clock) (i j : Nat) : c.tap (i+j)≤c.tap i-↑j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := c.decrease (i+j)
    rw [←Nat.add_assoc]
    omega

theorem below (c : Clock) {i j : Nat} (h : i<j) : pivot c j≤pivot c i-180 := by
  have l : address i + 1 + (address j-address i)=address j+1 := by
    unfold address command;omega
  have z := level c (address i+1) (address j-address i)
  rw [l] at z
  unfold pivot address command at *
  omega

theorem bound (c : Clock) (i : Nat) : pivot c i+1≤c.d-↑i := by
  have g := level c 0 (address i+1)
  rw [Nat.zero_add] at g
  have h : c.tap 0≤c.d := by unfold Clock.tap;omega
  unfold pivot address command at *
  omega

theorem point {a b : Clock} {p : Int} {i : Nat} (h : Covers a b p)
    (l : p≤pivot b i) : pivot a i=pivot b i := h.tap l

theorem save {a b : Clock} {p : Int} {i : Nat} (h : Covers a b p)
    (l : p≤pivot b i-134) (d : Ready b i) : Ready a i := by
  intro j f
  rw [point (i:=i) h (by omega),h.P,Ruler.same h.x _ _ (by omega)]
  exact d j f

structure Deck (r : Nat) where
  c : Clock
  power : c.P=2^r

namespace Deck
variable {r : Nat} (a : Deck r) (i : Nat)

def push : Deck r where
  c := {
    x := prepared a.c i
    d := a.c.d
    P := a.c.P
    E := a.c.E
    H := by
      intro j l
      have := bound a.c i
      rw [Ruler.same (keep a.c i) _ _ (by omega),keep a.c i _ (by omega)]
      exact a.c.H _ l
    B := fun k => (a.c.d-Queue.Flare.inspect (pivot a.c i-134) (2^(r+k))).toNat
    L := by
      intro k
      have := bound a.c i
      have := interior (pivot a.c i-134) (2^(r+k))
      rw [a.power,←Nat.pow_add,
        show a.c.d-↑(a.c.d-Queue.Flare.inspect (pivot a.c i-134) (2^(r+k))).toNat=
          Queue.Flare.inspect (pivot a.c i-134) (2^(r+k)) by omega]
      exact (base a.c i).changed _
  }
  power := a.power

theorem cover : Covers (a.push i).c a.c (pivot a.c i+1) :=
  ⟨rfl,rfl,rfl,keep a.c i⟩

theorem stays : pivot (a.push i).c i=pivot a.c i := by
  apply Rightmost.unique ((a.push i).c.change (address i+1))
  have d := a.c.change (address i+1)
  constructor
  · have z : frame a.c.x (a.c.P*2^(address i+1)) (pivot a.c i)≠frame a.c.x 0 (pivot a.c i) := by
      rw [Ruler.origin]
      exact d.1
    have g := moved (keep a.c i) z
    rw [Ruler.origin] at g
    exact g
  intro j l
  rw [(a.cover i).row _ _ (by omega),(a.cover i).x _ (by omega)]
  exact d.2 j l

theorem ready : Ready (a.push i).c i := by
  intro j h
  rw [a.stays i]
  exact readStrip a.c.x (pivot a.c i) i a.c.P 135 j h

end Deck
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
