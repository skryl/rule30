import Rule30.DoubleRelayPortFlow

/-!
Two admissions append 0 and 0010 independently behind every
older digit. A common sentinel appends the last 1. Only one of
the four possible queues has a high at any given payload position.
This permits exact all-time recognition on a single channel.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

abbrev Bits := Bool × Bool
def aWord : Word := [false]
def bWord : Word := [false,false,true,false]
def first (z : Bits) : Word := if z.1 then aWord else []
def second (z : Bits) : Word := if z.2 then bWord else []
def waiting (z : Bits) : Word := first z++second z
def payload (z : Bits) : Word := waiting z++[true]
def pair (z : Bits) : Word := [z.1,z.2]
def next (z : Bits) : Bits := (z.2,!z.1)
def spin (z : Bits) : Nat → Bits
  | 0 => z
  | k+1 => next (spin z k)

def target (i : Nat) : Bits :=
  [(false,false),(true,false),(false,true),(true,true),(false,true),(true,true)][i]!

def original (d : Word) (z : Bits) : Word := pair z++(d++[true])
def blanks (r : Nat) := List.replicate r false
def continued (r : Nat) (z : Bits) := original (blanks r) (next z)
def replacement (r : Nat) (z : Bits) :=
  blanks (6-(payload z).length)++continued r z

def issue (r i : Nat) : Word :=
  if i=2 ∨ i=3 then [] else replacement r (target i)

def body (r : Nat) (z : Bits) (i : Nat) :=
  if i<(payload z).length then (payload z).drop i else blanks (6-i)++continued r z

theorem unequal : payload (true,true)≠second (true,true)++first (true,true)++[true] :=
  by decide

theorem size (z : Bits) : (payload z).length≤6 := by cases z;decide +revert +kernel

theorem four (z : Bits) : next (next (next (next z)))=z := by cases z;decide +revert +kernel

theorem period (z : Bits) (k : Nat) : spin z (k+4)=spin z k := by
  rw [spin,spin,spin,spin,four]

theorem seeded (z : Bits) (k : Nat) : spin z (4*k)=z := by
  induction k with
  | zero => rfl
  | succ k h => rw [Nat.mul_succ,period,h]

theorem bodyStart (r : Nat) (z : Bits) : body r z 0=payload z := by
  rw [body,if_pos ((show ∀ z : Bits,0<(payload z).length by intro z;cases z;decide +revert) z)]
  rfl

theorem bodyEnd (r : Nat) (z : Bits) : body r z 6=continued r z := by
  rw [body,if_neg (Nat.not_lt.mpr (size z))];rfl

theorem arm (r : Nat) (z : Bits) (i : Nat) (u : i<6) :
    Serial.pop (issue r i) (body r z i)=body r z (i+1) ∧
      (body r z i).head?=some (decide (z=target i)) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases z with ⟨a,b⟩
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem sent (z : Bits) (i : Nat) (u : i<(payload z).length) :
    (payload z)[i]=true ↔ z=target i := by
  have e := (arm 0 z i (Nat.lt_of_lt_of_le u (size z))).2
  rw [body,if_pos u,List.head?_drop,List.getElem?_eq_getElem u] at e
  rw [Option.some.inj e,decide_eq_true_eq]

theorem positions (z : Bits) (i : Nat) (u : i<6) :
    z=target i ↔
      (z=(false,false) ∧ i=0) ∨ (z=(true,false) ∧ i=1) ∨
      (z=(false,true) ∧ (i=2 ∨ i=4)) ∨ (z=(true,true) ∧ (i=3 ∨ i=5)) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> cases z <;> decide +revert +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
