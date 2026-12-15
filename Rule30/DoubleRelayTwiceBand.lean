import Rule30.DoubleRelayReuseBand
import Rule30.TwoFiveStation

/-!
One binary digit, two independent incoming borrows. The physical bit
is written on ticks three and four. Replacing the first result is
allowed in both the arithmetic and the outgoing packet certificates.
-/
namespace Rule30.Two.Feedback.Five.Twice
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open OutPort.Reuse Ruler Control

def flags (q c : Bool) : State :=
  if q then (if c then 1 else 0) else (if c then 4 else 3)

def first (s : State) := decide (s.val≤1)
def second (s : State) := decide (s.val=1 ∨ s.val=4)

@[simp] theorem first_flags (q c : Bool) : first (flags q c)=q := by
  cases q <;> cases c <;> rfl

@[simp] theorem second_flags (q c : Bool) : second (flags q c)=c := by
  cases q <;> cases c <;> rfl

def head (d : Bool) := if d then 264865 else 62380
def tail (d : Bool) := if d then 140453 else 494135

def decode (d : Bool) (s : State) :=
  if d then flags false (decide (s=3))
  else flags (decide (s.val≤1)) (decide (s=0 ∨ s=4))

def pair (d q c : Bool) : Band := ⟨27,Plan.Packed.join 1 19 (head d) (packet (flags q c))⟩
def written (d q c : Bool) := tri (pair d q c)
def forced (d q c u : Bool) := OutPort.Reuse.patch (written d q c) 18 u

def scan (a : Band) : List Bool → Band
  | [] => a
  | b::ds => scan (if b then tri a else a.next) ds

private def plans (d q c u : Bool) : String × String × State := [
  ("1333","13333",3),("1333","13333",3),
  ("1333","13333",4),("1333","13333",3),
  ("3133","13333",1),("3133","31333",1),
  ("1333","13333",0),("1333","13333",1),
  ("3331","13333",4),("1333","13333",4),
  ("1333","13333",3),("1333","13333",1),
  ("3331","13333",4),("1333","13333",4),
  ("3313","13333",3),("1333","13333",1)
][8*d.toNat+4*q.toNat+2*c.toNat+u.toNat]!

def leftPath (d q c u : Bool) := Stride.parse (plans d q c u).1
def rightPath (d q c u : Bool) := Stride.parse (plans d q c u).2.1
def dest (d q c u : Bool) := (plans d q c u).2.2
def half (d q c u : Bool) := scan (forced d q c u) (leftPath d q c u)
def prepend (d : Bool) (v : Band) : Band :=
  ⟨19+v.width,Plan.Packed.join 1 19 (tail d) v.word⟩
def full (d q c u : Bool) := scan (prepend d (half d q c u)) (rightPath d q c u)

theorem safe (d : Bool) : Dense.safe (head d)=true ∧ Dense.safe (tail d)=true := by
  decide +revert +kernel

theorem atThree (d q c : Bool) :
    let s := written d q c
    (head d).testBit 18=d ∧ s.Shows 18 (d ^^ q) ∧
    s.Shows 19 false ∧ s.Shows 20 c ∧ 20≤s.width := by
  decide +revert +kernel

theorem border (d q c u : Bool) :
    20≤(forced d q c u).width ∧
    Packet.agree 2 (Packet.evolve (forced d q c u).word 9)
      (Packet.evolve (written d q c).word 9)=true := by
  decide +revert +kernel

theorem check (d q c u : Bool) :
    Stride.elapsed (leftPath d q c u)=10 ∧ Stride.elapsed (rightPath d q c u)=13 ∧
    8≤(full d q c u).width ∧ Packet.agree 8 (full d q c u).word (packet (dest d q c u))=true ∧
    decode d (dest d q c u)=flags (q && !d) (c && !u) := by
  decide +revert +kernel

theorem scanSound {x : Row} {a : Band} (h : a.Has x 0) (ds : List Bool) :
    (scan a ds).Has (frame x (Stride.elapsed ds)) 0 := by
  induction ds generalizing x a with
  | nil => rw [scan,Stride.elapsed,Ruler.origin];exact h
  | cons b ds ih =>
    rw [scan,Stride.elapsed,Ruler.add]
    cases b
    · exact ih h.step
    exact ih (triple h)

theorem pack {x : Row} {a : Band} (h : a.Has x 0) : Packet.Has x 0 a.width a.word :=
  fun i hi => (h i hi).symm

end Rule30.Two.Feedback.Five.Twice
