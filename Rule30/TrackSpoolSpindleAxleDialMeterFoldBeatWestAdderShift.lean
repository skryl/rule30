import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderScan

/-!
Move the active adder four rays east. The pulse compiler below looks
ahead by two fixed pairs. It has no access to the value arriving on
ray 8. A three-tick adapter complements and keeps that value, then a
fresh ordinary four-cell instruction stream uses it as carry input.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 5400
set_option maxHeartbeats 2200000

def zero : Op := (false,false)
def firstPair (l : List Op) := l.headD zero
def edge (p q : Op) : Bits :=
  let d := q.2 ^^ (p.1 || p.2)
  (q.1 ^^ (d || p.1),d,p.1,p.2)
def stage (l : List Op) := edge (firstPair l) (firstPair l.tail)
def pull (r s : Bits) : Op :=
  let a := s.2.1 ^^ (r.1 || r.2.1)
  (s.1 ^^ (a || r.1),a)
def drive : List Op → List Op
  | [] => []
  | p::l => pull (stage (p::l)) (stage l)::drive l
def bridge : List Op := [zero,zero,(true,true)]
def carryIn (w : Word) := drive (bridge ++ compile w)

def Shift (x : Row) (t : Nat) (l : List Op) (r : Bits) :=
  Slot x t (drive l) (stage l,r)

variable {x : Row} {l v : List Op} {p : Op} {t : Nat} {r : Bits} {h c : Bool} {w : Word}

theorem edgeRule (p q s : Op) :
    step (edge p q) (pull (edge p q) (edge q s))=edge q s := by
  obtain ⟨a,b⟩ := p
  obtain ⟨d,e⟩ := q
  obtain ⟨f,g⟩ := s
  revert a b d e f g
  decide +kernel

theorem size (l : List Op) : (drive l).length=l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [drive,List.length_cons,List.length_cons,ih]

theorem Shift.flag (g : Shift x t l r) : Joint.flag x t=bit r := g.result

theorem Shift.next (g : Shift x t (p::l) r) :
    Shift x (t+1) l (step r p) := by
  rw [Shift,drive] at g
  have a := Joint.next g
  rw [←Carrier.add] at a
  have e : step (stage (p::l)) (pull (stage (p::l)) (stage l))=stage l :=
    edgeRule p (firstPair l) (firstPair l.tail)
  have f : tick (stage (p::l),r) (pull (stage (p::l)) (stage l))=
      (stage l,step r p) := Prod.ext e rfl
  rw [f] at a
  exact a

theorem Shift.run (g : Shift x t (v++l) r) :
    Shift x (t+v.length) l (v.foldl step r) := by
  induction v generalizing t r with
  | nil => exact g
  | cons p v ih =>
    rw [List.cons_append] at g
    rw [List.length_cons,List.foldl_cons,show t+(v.length+1)=t+1+v.length by omega]
    exact ih g.next

theorem Slot.invert (g : Slot x t (carryIn w) (entry false h)) :
    Shift x (t+3) (compile w) (acc (!h)) := by
  have a : Shift x t (bridge++compile w) (true,true,false,h) := g
  have d := a.run
  rw [show bridge.length=3 by rfl,
    show bridge.foldl step (true,true,false,h)=acc (!h) by cases h <;> rfl] at d
  exact d

theorem Shift.midpoint {p : Digit} (g : Shift x t (compile (p::w)) (acc c)) :
    Shift x (t+4) (tail++compile w) (mid p c) := by
  have a : Shift x t (head p++(tail++compile w)) (acc c) := by
    simpa only [compile,List.flatMap_cons,pulses,List.append_assoc] using g
  exact a.run

theorem Shift.nextBit {p : Digit} (g : Shift x t (compile (p::w)) (acc c)) :
    Shift x (t+6) (compile w) (acc (carry p c)) := by
  have a := g.midpoint.run
  rw [show tail.length=2 by rfl,show t+4+2=t+6 by omega,(Adder.table p c).2.1] at a
  exact a

def upper (x : Row) (t : Nat) : Nat → Nat
  | 0 => (flag x t).toNat
  | n+1 => (flag x (t+4)).toNat+2*upper x (t+6) n

theorem Shift.add (g : Shift x t (compile w) (acc c)) :
    upper x t w.length=first w+second w+c.toNat := by
  induction w generalizing c t with
  | nil => rw [List.length_nil,upper,g.flag];simp [first,second,number,bit,acc]
  | cons p w ih =>
    rw [List.length_cons,upper,g.midpoint.flag,(Adder.table p c).1,ih g.nextBit]
    have a := (Adder.table p c).2.2.2
    simp only [first,second,number] at *
    omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint
