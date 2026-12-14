import Rule30.CountedWire

/-!
The two literal input cells need no preprocessing. After a gate
and an arbitrary number of transfers, the result becomes the start
state for any stream of trit instructions.
-/
namespace Rule30.Counted
open Packet Watched.Control.Twelve
open Watched.Gates (Op result)

variable {r : Row} {j : Int} {w : Nat → Fin 3} {n x : Nat} {b q a c : Bool} {g : Op}

theorem time_next (n : Nat) (b : Bool) : time (n+1) b = 60 + time n b := by
  unfold time
  omega

theorem Staged.carry (h : Staged r j n b x w) (tag : Tag x q) :
    trit.Ready (run r (time n b)) (j+time n b) (decode b q) w := by
  induction n generalizing r j x with
  | zero => simpa only [time,Nat.mul_zero,Nat.zero_add] using h.release tag
  | succ n ih =>
    have e : Tag (after x 2) q := by simpa only [Bool.not_not] using tag.step.step
    rw [time_next,run_add,Int.natCast_add,←Int.add_assoc]
    exact ih (h.next tag.odd) e

theorem Staged.launch (h : Staged r j (n+1) b x w) (gate : Cargo.present x g a c) :
    trit.Ready (run r (time (n+1) b)) (j+time (n+1) b) (decode b (result g a c)) w := by
  rw [time_next,run_add,Int.natCast_add,←Int.add_assoc]
  exact (h.next (Cargo.odd gate)).carry (Cargo.computed gate)

theorem Staged.step (h : Staged r j (n+1) b x w) (gate : Cargo.present x g a c) (k : Nat) :
    let t := time (n+1) b
    trit.Ready (run r (t+216*k)) (trit.position (j+t) k)
      (trit.advance (decode b (result g a c)) w k) (fun i => w (i+k)) := by
  dsimp only
  rw [run_add]
  exact (h.launch gate).run trit_valid k

/-- Any word of an arbitrary three-state automaton, followed by the
same untouched continuation, on one orbit. -/
theorem Staged.execute {α : Type} (δ : α → Fin 3 → Fin 3) (u : List α)
    (h : Staged r j (n+1) b x (Machine.stream (Trit.compile δ u) w))
    (gate : Cargo.present x g a c) :
    let t := time (n+1) b
    let k := (Trit.compile δ u).length
    trit.Ready (run r (t+216*k)) (trit.position (j+t) k)
      (Trit.eval δ (decode b (result g a c)) u) w := by
  dsimp only
  rw [run_add,←Trit.execute_compile]
  exact (h.launch gate).execute trit_valid

def row (j : Int) (n : Nat) (b : Bool) (x : Nat) (w : Nat → Fin 3) : Row := fun i =>
  if i < j then trit.initial 0 w (i-j)
  else if i < j+89 then bridge.testBit (i-j).toNat
  else (pack (blocks n b) x).testBit (i-(j+89)).toNat

theorem staged (j : Int) (n : Nat) (b : Bool) (x : Nat) (w : Nat → Fin 3) :
    Staged (row j n b x w) j n b x w := by
  constructor
  · intro k i hi
    have e := (trit.initialized trit_valid 0 w).tape k i hi
    rw [e,row,offset,offset,if_pos (by omega)]
    congr 1
    omega
  · intro i hi
    rw [row,if_neg (by omega),if_pos (by omega)]
    congr 1
    omega
  · intro i
    rw [row,if_neg (by omega),if_neg (by omega)]
    congr 1
    omega

def operand (j : Int) (n : Nat) (b : Bool) := j+89+↑(12*blocks n b+8)

theorem Staged.inputs (h : Staged r j n b x w) (gate : Cargo.present x g a c) :
    r (operand j n b)=a ∧ r (operand j n b+1)=c := by
  have p := Cargo.inputs gate 0
  change seed 2 x 33 = a ∧ seed 2 x 34 = c at p
  have e : x.testBit 8=a ∧ x.testBit 9=c :=
    ⟨(read 2 x 8).symm.trans p.1,(read 2 x 9).symm.trans p.2⟩
  rw [operand,show j+89+↑(12*blocks n b+8)+1=j+89+↑(12*blocks n b+9) by omega,
    ←h.data,←h.data,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,extract]
  exact e

end Rule30.Counted
