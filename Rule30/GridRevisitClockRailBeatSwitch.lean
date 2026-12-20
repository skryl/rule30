import Rule30.GridRevisitClockRailBeatIdle

/-!
Install two literal inputs five cells apart on the otherwise
unbroken periodic field. Any low input launches a digit and three
full pulses. The first input determines the digit and the second
determines the marker. Their distance from the tap is unbounded.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Switch
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}
variable {a c : Bool} {m : Nat}

def row (m : Nat) (a b : Bool) : Row := fun j =>
  if j=60*↑m+64 then a else if j=60*↑m+69 then b else blank j

def seed (a b : Bool) := 0xd9e407ae1f293d5d96007ae1f293d5d9e+2^63*a.toNat+2^58*b.toNat
def digit (a : Bool) : Digit.D := if a then 1 else 0
def line (a b : Bool) :=
  (pulse.take 4).reverse ++ ((past pulse (Digit.delay 3 (digit a))).reverse ++
    Digit.lead (digit a) b)

theorem inputs (m : Nat) (a b : Bool) :
    row m a b (60*↑m+64)=a ∧ row m a b (60*↑m+69)=b := by
  simp [row]

theorem off (m : Nat) : row m true true=blank := by
  funext j
  rw [row]
  split
  · rename_i h
    rw [blank,field,show (24-j)%60=20 by omega];decide
  split
  · rename_i h
    rw [blank,field,show (24-j)%60=15 by omega];decide
  rfl

theorem window (m u : Nat) (a b : Bool) :
    Window (snapshot (row m a b) (60*m+127+u)) u 132 (seed a b).testBit := by
  have z : ∀j : Fin 132, (if j.val=63 then a else if j.val=58 then b
      else (word 0).testBit ((17+j.val)%60))=(seed a b).testBit j.val := by
    cases a <;> cases b <;> decide +kernel
  intro j l
  simp only [snapshot,row,blank,field,
    show ((↑(60*m+127+u:Nat):Int)-↑(u+j:Nat)=60*↑m+64) ↔ j=63 by omega,
    show ((↑(60*m+127+u:Nat):Int)-↑(u+j:Nat)=60*↑m+69) ↔ j=58 by omega,
    show ((24-((↑(60*m+127+u:Nat):Int)-↑(u+j:Nat)))%60).toNat=(17+j)%60 by omega]
  exact z ⟨j,l⟩

theorem checked (h : (a && b)=false) : Trigger.check 132 (seed a b) (line a b)=true := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

theorem boot (h : (a && b)=false) (g : Window x n 132 (seed a b).testBit) :
    Digit.Ready (steps x 4) (n+132) 3 (digit a) b := by
  obtain ⟨s,l⟩ := Trigger.split (Trigger.follows g (checked h))
  obtain ⟨q,w⟩ := Trigger.split l
  rw [Future,List.reverse_reverse] at s q
  rw [show (pulse.take 4).reverse.length=4 by rfl] at s q w
  have z := Twin.past_len (p:=pulse) rfl (Digit.delay 3 (digit a))
  rw [List.length_reverse,z] at q w
  exact ⟨rfl,s,q,w⟩

end Rule30.Grid.Revisit.ClockRail.Beat.Switch
