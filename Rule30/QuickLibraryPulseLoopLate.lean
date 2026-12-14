import Rule30.QuickLibraryPulseLoopUse

/-!
A distant pair reaches successive probes. A stored result controls
the second read. The physical left half is identical for all four
settings, and both right inputs are literal single cells.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop.Late

def input (a d : Bool) := 673 + 2^554*a.toNat + 2^1791*d.toNat
def row (a d : Bool) := start scanner (input a d)
def state (a d : Bool) := word scanner (input a d) 110

def front : Bool → Bool → Nat
  | false,false => 0x320aa1
  | false,true => 0x14e2a1
  | true,false => 0x31b355
  | true,true => 0x273355

def arrival (a d : Bool) := if a then 110 else if d then 111 else 277

def clearTo (z w : Nat) : Nat → Bool
  | 0 => w%2^23==z
  | k+1 => !w.testBit 2 && clearTo z (Cmd.probe.next w) k

def first (w : Nat) : Nat → Bool
  | 0 => w.testBit 2
  | k+1 => !w.testBit 2 && first (Cmd.probe.next w) k

variable {w k z : Nat}

private theorem tail (w k : Nat) :
    word scanner w (k+1)=word scanner (Cmd.probe.next w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [word,ih]
    rfl

theorem checked (h : clearTo z w k=true) : word scanner w k%2^23=z := by
  induction k generalizing w with
  | zero => exact beq_iff_eq.mp h
  | succ k ih =>
    rw [clearTo,Bool.and_eq_true] at h
    rw [tail]
    exact ih h.2

theorem timed (h : first w k=true) :
    control scanner w k=true ∧ ∀ j<k, control scanner w j=false := by
  induction k generalizing w with
  | zero => exact ⟨h,fun _ l => by omega⟩
  | succ k ih =>
    rw [first,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨a,b⟩ := ih h.2
    constructor
    · rw [control,tail]
      exact a
    rintro (_|j) lt
    · exact h.1
    rw [control,tail]
    exact b j (by omega)

set_option exponentiation.threshold 4096

theorem register (a d : Bool) : Reg false (input a d) := by
  unfold Reg
  cases a <;> cases d <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem calculate (a d : Bool) :
    clearTo (front a d) (input a d) 110=true := by
  cases a <;> cases d <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem detects (a d : Bool) :
    first (input a d) (arrival a d)=true := by
  cases a <;> cases d <;> decide +kernel

theorem data (a d : Bool) : state a d%2^23=front a d :=
  checked (calculate a d)

theorem earliest (a d : Bool) :
    alarm.fires (run (row a d) (52*arrival a d)) ∧
    ∀ t<52*arrival a d, ¬alarm.fires (run (row a d) t) := by
  obtain ⟨e,u⟩ := timed (detects a d)
  have h := register a d
  refine ⟨(running scanner h _).report.mpr ⟨rfl,e⟩,?_⟩
  intro t lt f
  obtain ⟨_,_,hit⟩ := (exact_time scanner h t).mp f
  rw [u _ (by omega)] at hit
  contradiction

end Rule30.Quick.Seven.Library.Pulse.Loop.Late
