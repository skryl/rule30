import Rule30.CompassBellApertureSevenSoundPortChorusGuard

/-!
Install the same contact at one command out of twelve, independently
of the word. The strip covers thirty rays. Thirty-six levels of the
ordinary Queue separate successive contacts.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base interior)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has)
open Rotor.Front.Pair.Compass.Pulse (Word)
open ForwardLoom.Glass (Covers above higher fixed moved)
open Ruler (frame)

def command (i : Nat) := 12*i+1
def address (i : Nat) := 3*command i
def target : Word := [true,true,false,false,true,true,false,false,true,true,false]
def pivot (c : Clock) (i : Nat) := c.tap (address i+1)
def stamp (i : Nat) := Queue.launch (address i) target
def train : Nat := stock+2^29

def setStrip (x : Row) (q : Int) (t : Nat) : Nat → Row
  | 0 => x
  | n+1 => ForwardLoom.Glass.set (setStrip x q t n) (q-↑n) t (train.testBit (29-n))

theorem keepStrip (x : Row) (q : Int) (t n : Nat) (j : Int) (l : q+1≤j) :
    setStrip x q t n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [setStrip,above _ _ _ _ _ (by omega),ih]

theorem readStrip (x : Row) (q : Int) (t n i : Nat) (h : i<n) :
    frame (setStrip x q t n) t (q-↑i)=train.testBit (29-i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : i=n
    · rw [setStrip,z,ForwardLoom.Glass.fixed]
    rw [setStrip,higher _ _ _ _ _ _ (by omega),ih (by omega)]

def prepared (c : Clock) (i : Nat) :=
  setStrip c.x (pivot c i) (c.P*stamp i) 30

theorem base (c : Clock) (i : Nat) : Base (prepared c i) (pivot c i-29) 47 := by
  intro j h
  unfold prepared
  rw [setStrip,ForwardLoom.Glass.set,if_pos (show j<pivot c i-↑(29:Nat) by omega)]
  rfl

theorem keep (c : Clock) (i : Nat) (j : Int) (l : pivot c i+1≤j) :
    prepared c i j=c.x j := keepStrip _ _ _ _ _ l

def Ready (c : Clock) (i : Nat) :=
  Has (c.row (stamp i)) (pivot c i-29) 30 train

theorem level (c : Clock) (i j : Nat) : c.tap (i+j)≤c.tap i-↑j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := c.decrease (i+j)
    rw [←Nat.add_assoc]
    omega

theorem below (c : Clock) {i j : Nat} (h : i<j) : pivot c j≤pivot c i-36 := by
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
    (l : p≤pivot b i-29) (d : Ready b i) : Ready a i := by
  intro j f
  rw [point (i:=i) h (by omega),h.row _ _ (by omega)]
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
    B := fun k => (a.c.d-Queue.Flare.inspect (pivot a.c i-29) (2^(r+k))).toNat
    L := by
      intro k
      have := bound a.c i
      have := interior (pivot a.c i-29) (2^(r+k))
      rw [a.power,←Nat.pow_add,
        show a.c.d-↑(a.c.d-Queue.Flare.inspect (pivot a.c i-29) (2^(r+k))).toNat=
          Queue.Flare.inspect (pivot a.c i-29) (2^(r+k)) by omega]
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
  rw [a.stays i,show pivot a.c i-29+↑j=pivot a.c i-↑(29-j : Nat) by omega]
  exact (congrArg (Nat.testBit train) (show j=29-(29-j) by omega)).trans
    (readStrip a.c.x (pivot a.c i) (a.c.P*stamp i) 30 (29-j) (by omega)).symm

end Deck
end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
