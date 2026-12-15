import Rule30.DoubleTapePentPrimeGate

/-!
Serial arithmetic with overwritten output bits fed back as the next
full adder's first input. All measurements are on one evolving row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback Routing.Op
open Five.Guarded (after_after)
set_option Elab.async false

def tape (k : Nat) (d : Bool) : Word → Row → Row
  | [],y => y
  | b::xs,y => (reader d).make k (!b) (tape k d xs y)

def Live (k : Nat) (d : Bool) (xs : Word) (x y : Row) (q : Reg) :=
  Five.Held x (tape k d xs y) (packet q)

def advance (k n : Nat) (x : Row) := Five.Guarded.after x (ticks k*n) (cells k*n)

def samples (k : Nat) (f : Row → Bool) : Nat → Row → Word
  | 0,_ => []
  | n+1,x => f x::samples k f n (stroke k x)

def raw (k : Nat) (x : Row) := stored (stroke k x)

variable {k n : Nat} {x y : Row} {q : Reg} {d b c : Bool} {xs ys : Word}

theorem tape_pins (k : Nat) (d : Bool) (xs : Word) (a : Pins x n y) :
    Pins (tape k d xs x) (cells k*xs.length+n) (tape k d xs y) := by
  induction xs with
  | nil => simpa only [tape,List.length_nil,Nat.mul_zero,Nat.zero_add] using a
  | cons b xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (cells k*xs.length),Nat.add_assoc]
    exact preserve d (!b) k ih

theorem tape_append (k : Nat) (d : Bool) (xs ys : Word) (y : Row) :
    tape k d (xs++ys) y=tape k d xs (tape k d ys y) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.cons_append,tape,tape,ih]

theorem Live.gate (a : Live k d (b::xs) x y q) : Ready k d b x (tape k d xs y) q := a

theorem Live.tail (a : Live k d (b::xs) x y q) : Live k d xs (stroke k x) y (next d b q) :=
  a.gate.receive

theorem Live.switched (a : Live k d (b::xs) x y q) :
    Live k d xs (Recurrent.frame ((Front.Receiver.cell k).edit x) 6) y (next d (!b) q) :=
  a.gate.switched

theorem Live.chain (a : Live k d xs x y q) :
    Five.Held (advance k xs.length x) y (packet (finish d xs q)) := by
  induction xs generalizing x q with
  | nil =>
    have e : advance k 0 x=x := by
      funext j
      simp [advance,Five.Guarded.after,shift,Ruler.origin]
    rw [List.length_nil,e]
    exact a
  | cons b xs ih =>
    have e := ih a.tail
    rw [advance,stroke,after_after,Nat.add_comm (ticks k),Nat.add_comm (cells k),
      ←Nat.mul_succ,←Nat.mul_succ] at e
    exact e

theorem Live.split (a : Live k d (ys++xs) x y q) :
    Live k d xs (advance k ys.length x) y (finish d ys q) := by
  rw [Live,tape_append] at a
  exact Live.chain (k:=k) (d:=d) (xs:=ys) a

theorem Live.wires (a : Live k d xs x y q) :
    samples k (inputBit k) xs.length x=xs ∧
    samples k (outputBit k) xs.length x=result d xs q ∧
    samples k (raw k) xs.length x=(if d then result d xs q else xs) := by
  induction xs generalizing x q with
  | nil => cases d <;> exact ⟨rfl,rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨r,s,t⟩ := ih a.tail
    obtain ⟨p,z⟩ := a.gate.pins
    have h : raw k x=(next d b q).1 := (registers a.gate.receive).1
    rw [List.length_cons,samples,samples,samples,result,p,z,h,(step d b q).2.2.2.1,r,s,t]
    cases d <;> exact ⟨rfl,rfl,rfl⟩

theorem Live.adder (a : Live k d (b::xs) x y q) :
    outputBit k x=(inputBit k x ^^ stored x ^^ carry x) := by
  rw [a.gate.pins.1,a.gate.pins.2,(registers a).1,(registers a).2]
  rfl

theorem Live.feedback (a : Live k true (b::c::xs) x y q) :
    let z := stroke k x
    let e := Recurrent.frame ((Front.Receiver.cell k).edit x) 6
    stored z=outputBit k x ∧ stored e=(!outputBit k x) ∧
    inputBit k z=c ∧ inputBit k e=c ∧
    outputBit k z=(c ^^ outputBit k x ^^ carry z) ∧
    outputBit k e=(c ^^ (!outputBit k x) ^^ carry e) ∧
    (outputBit k z≠outputBit k e ↔ stored x=carry x) := by
  obtain ⟨r,s⟩ := a.gate.feedback
  have h := a.tail.adder
  have g := a.switched.adder
  rw [a.tail.gate.pins.1,r] at h
  rw [a.switched.gate.pins.1,s] at g
  refine ⟨r,s,a.tail.gate.pins.1,a.switched.gate.pins.1,h,g,?_⟩
  rw [a.tail.gate.pins.2,a.switched.gate.pins.2,(registers a).1,(registers a).2]
  clear a r s h g
  rcases q with ⟨v,w⟩
  decide +revert +kernel

theorem Live.division (a : Live k true xs x y empty) :
    let r := advance k xs.length x
    3*val (samples k (outputBit k) xs.length x)=
      val (samples k (inputBit k) xs.length x)+2^xs.length*((stored r).toNat+(carry r).toNat) ∧
    samples k (raw k) xs.length x=samples k (outputBit k) xs.length x := by
  obtain ⟨p,z,h⟩ := a.wires
  have e := third xs empty
  rw [show weight empty=0 by rfl,Nat.add_zero] at e
  dsimp only
  rw [p,z,h,(registers a.chain).1,(registers a.chain).2]
  exact ⟨e,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
