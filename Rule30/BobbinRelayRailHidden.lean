import Rule30.BobbinRelayRailConsume

/-!
A latent bit survives a constant OR and a complete register replacement.
The first three carries and all 36 cells of the new register agree for
both inputs. Carries four and five expose the hidden information.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
open RingScan Carry Shadow.Control
set_option Elab.async false

/-- The overlapping first and last triples in a five-layer computation. -/
abbrev Five := Signal × Signal

def head (x : Tape) (i : Nat) : Five := (inlet x i,inlet (passes x 2) i)

def march (q : Five) (b : Bool) : Five :=
  let r := move q.1 b
  (r,move q.2 r.2.1.bit)

def idle : Signal := (cold,cold,cold)

def track (x : Tape) : Nat → Five
  | 0 => (idle,idle)
  | i+1 => march (track x i) (x i)

theorem tracks (x : Tape) (n : Nat) : head x n=track x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [track,←ih];rfl

theorem compared {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i) : head x n=track y n := by
  rw [tracks]
  induction n with
  | zero => rfl
  | succ n ih => rw [track,track,ih (fun _ l => h _ (by omega)),h _ (by omega)]

def first (y : Bool) : Tape :=
  (if y then 0xe3ccfd7ee1801e03c4 else 0xe3ccfd7ee17fc7304e : Nat).testBit

def written (y v : Bool) : Tape :=
  let w := if y then 0x18521021325b716d9c else 0x185219d17b945226d2
  (w+2^41*v.toNat : Nat).testBit

def second (y v : Bool) : Tape :=
  let w := if y then
      (if v then 0x1801e03b2261d870d4bc7e6b2a4 else 0x1801e03b225a0ddbb4bc7e6b2a4)
    else
      (if v then 0x1801e03b2261dfef4c5f1abba9e else 0x1801e03b225c69346c5f1abba9e)
  (w : Nat).testBit

def hidden (v : Bool) : State := if v then 3 else 4

theorem header (y : Bool) (i : Nat) (l : i<72) :
    first y i=Rec.concat (register false (Contact.wire true y)) 36 Contact.plate i := by
  have h (y : Bool) (i : Fin 72) :
      first y i.val=Rec.concat (register false (Contact.wire true y)) 36 Contact.plate i.val := by
    decide +revert +kernel
  exact h y ⟨i,l⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem record (y v : Bool) (i : Nat) (l : i<72) :
    replace (emit idle (first y)) 41 v i=written y v i := by
  have h (y v : Bool) (i : Fin 72) :
      replace (emit idle (first y)) 41 v i.val=written y v i.val := by
    decide +revert +kernel
  exact h y v ⟨i,l⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem conceal (y v : Bool) (i : Nat) (l : i<72) :
    emit idle (written y v) i=second y v i := by
  have h (y v : Bool) (i : Fin 72) :
      emit idle (written y v) i.val=second y v i.val := by
    decide +revert +kernel
  exact h y v ⟨i,l⟩

theorem register0 (y v : Bool) (i : Nat) (l : i<36) :
    second y v (72+i)=register true 0 i := by
  have h (y v : Bool) (i : Fin 36) :
      second y v (72+i.val)=register true 0 i.val := by
    decide +revert +kernel
  exact h y v ⟨i,l⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finite (y v : Bool) :
    sweep idle (written y v) 72=key 1 ∧
    track (second y v) 108=(key 0,key (hidden v)) := by
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
