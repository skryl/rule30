import Rule30.BobbinRelayRailHistory

/-!
A third 36-ray instruction. On four of the five input states, it
generates two adjacent operands and a zero. The raw OR output one tick
later selects the next state. Its 0 and 1 continuations are forced even
when only the gate output changes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
open RingScan Carry Shadow.Control
set_option Elab.async false

def plate : Tape := (0xe3ccfd7ee : Nat).testBit
def wire (x y : Bool) : State := if x then (if y then 1 else 3) else (if y then 0 else 4)

def value : State → Bool
  | 2 | 4 => false
  | _ => true

def target (a : State) (v : Bool) : State := if a=2 ∨ v then 1 else 3

def word (v : Bool) : State → Nat
  | 0 => if v then 0x185210229 else 0x1689cf969
  | 1 => if v then 0x185210233 else 0x1689cf973
  | 2 => if v then 0x185219d3c else 0x185219e7c
  | 3 => if v then 0x185219d17 else 0x1689a20d7
  | 4 => if v then 0x185219e41 else 0x1689a2081

def signal (a : State) (v : Bool) : Tape := (word v a).testBit

theorem pair (x y v : Bool) :
    Stack.slice (signal (wire x y) (value (wire x y))) 4=(x,y,false) ∧
    value (wire x y)=(x || y) ∧ target (wire x y) v=(if v then 1 else 3) := by
  decide +revert +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem table (a : State) :
    sweep (key a) plate 36=boundary ∧
    ∀ i : Fin 36,emit (key a) plate i.val=signal a (value a) i.val := by
  decide +revert +kernel

theorem border (a : State) (v : Bool) (i : Nat) (l : i<36)
    (e : i<2 ∨ 34≤i) : signal a v i=signal a (value a) i := by
  have h (a : State) (v : Bool) (i : Fin 36) :
      i.val<2 ∨ 34≤i.val → signal a v i.val=signal a (value a) i.val := by
    decide +revert +kernel
  exact h a v ⟨i,l⟩ e

theorem gate (a : State) (v : Bool) (i : Nat) (l : i<36) :
    push (signal a v) i=replace (push (signal a (value a))) 6 v i := by
  have h (a : State) (v : Bool) (i : Fin 36) :
      push (signal a v) i.val=replace (push (signal a (value a))) 6 v i.val := by
    decide +revert +kernel
  exact h a v ⟨i,l⟩

private def digit : Fin 3 → Carry
  | 0 => cold
  | 1 => warm
  | 2 => hot

private theorem digits (q : Carry) : ∃ i,digit i=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem emits (a : State) (v : Bool) (q : Signal) :
    sweep q (signal a v) 36=key (target a v) := by
  have e (i j k : Fin 3) (a : State) (v : Bool) :
      sweep (digit i,digit j,digit k) (signal a v) 36=key (target a v) := by
    decide +revert +kernel
  rcases q with ⟨x,y,z⟩
  obtain ⟨i,rfl⟩ := digits x
  obtain ⟨j,rfl⟩ := digits y
  obtain ⟨k,rfl⟩ := digits z
  exact e i j k a v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Contact
