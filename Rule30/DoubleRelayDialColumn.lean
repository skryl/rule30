import Rule30.DoubleRelayDialRun

/-! One column on every step of the ordinary cyclic tag run.
The initial and recurrent older words can differ arbitrarily. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (z : Bits)

def input (s : Supply) (z : Bits) := Mealy.input (program s) (pack z)
def encoder (s : Supply) :=
  Mealy.compile (program s) (phases s.later) (phases s.later) parse
def probe (s : Supply) (z : Bits) := FiveRead.read (run (input s z))

theorem compiled : (encoder s).row (start s.initial z)=input s z := by
  rw [encoder,(repeats s).encoded];rfl

theorem common (y : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    input s y j=input s z j := Mealy.exterior _ _ _ _ l

theorem events (b : Bool) (t : Nat) :
    Mealy.report b (probe s z) t ↔
      ∃ i,t=Mealy.date i ∧ (source s z i).tape.head?=some b := by
  have e := (execution s z).events b t
  rw [zero] at e
  simp only [probe,input,e,predicted,Option.some.injEq]

theorem every (i : Nat) (b : Bool) :
    Mealy.report b (probe s z) (Mealy.date i) ↔ (source s z i).tape.head?=some b := by
  rw [events]
  constructor
  · rintro ⟨j,u,v⟩;unfold Mealy.date at u;rwa [show i=j by omega]
  exact fun v => ⟨_,rfl,v⟩

def pair (s : Supply) (z : Bits) (i : Nat) :=
  pins (run (input s z) (Serial.writeTime (3*i)))

theorem stored (k p : Nat) (l : p<phases s.later) :
    pair s z (atTurn s k p)=orient p (spin z k) := by
  have h := (execution s z).written (atTurn s k p)
  rw [zero,(atStep _ _ _ _ l).1] at h
  exact twoPins h

theorem pendingAt (k j : Nat) (u : j≤s.later.length) :
    let i := atTurn s k (j+4)
    let y := orient (j+4) (pair s z i)
    (source s z i).tape=(old s k).drop j++[true,y.1,y.2] := by
  dsimp only
  rw [stored _ _ _ _ (by unfold phases;omega),atTurn,reached _ _ _ _ (by unfold phases;omega)]
  have v : ∀ p z,orient p (orient p z)=z := by
    intro p y;unfold orient;split <;> rfl
  rw [v]
  exact delayed _ _ _ _ u

theorem atGate (k : Nat) :
    let y := pair s z (atTurn s k 4)
    let i := atTurn s k (s.later.length+5)
    (source s z i).tape=[y.1,y.2,true] ∧
      Mealy.report y.1 (probe s z) (Mealy.date i) ∧
      Mealy.report y.2 (probe s z) (Mealy.date (i+1)) := by
  dsimp only
  rw [stored _ _ _ _ (by unfold phases;omega),every,every,atTurn]
  rw [reached _ _ _ _ (by unfold phases;omega),Nat.add_assoc,reached _ _ _ _ (by unfold phases;omega)]
  have a := (entrance (old s k) s.later (spin z k) 0 (by decide)).1
  have b := (entrance (old s k) s.later (spin z k) 1 (by decide)).1
  dsimp only [here]
  rw [Nat.add_zero] at a
  rw [a,b]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
