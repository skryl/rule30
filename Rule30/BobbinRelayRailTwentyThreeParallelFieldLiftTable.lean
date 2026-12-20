import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftCheck

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Finite maps for the certificate. Every accepted lookup is checked against a row of the table. Sorting and the Python code that constructs the data play no role in soundness.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

structure Table where
  count : Nat
  entries : Nat

def Table.row (a : Table) (i : Nat) : Nat := (a.entries >>> (44*i))%2^44
def Table.key (a : Table) (i : Nat) := a.row i / 4096
def Table.value (a : Table) (i : Nat) := a.row i % 4096

def Table.seek (a : Table) (x : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | n+1,l,h =>
    let j := (l+h)/2
    let y := a.key j
    if y=x then j
    else if y<x then a.seek x n (j+1) h else a.seek x n l j

def Table.index (a : Table) (x : Nat) := a.seek x 13 0 a.count
def Table.has (a : Table) (x : Nat) :=
  let j := a.index x
  decide (j<a.count) && (a.key j == x)

def Table.find (a : Table) (x : Nat) :=
  let j := a.index x
  if j<a.count ∧ a.key j=x then a.value j else 0

def verify (f : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | j,n+1 => f j && verify f (j+1) n

variable {j n i : Nat} {a : Table}

theorem entry {f : Nat → Bool} (h : verify f j n=true) (l : j≤i) (r : i<j+n) :
    f i=true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at h
    by_cases c : i=j
    · exact c.symm ▸ h.1
    exact ih h.2 (by omega) (by omega)

theorem together {f : Nat → Bool} {r : Nat} (h : verify f j n=true)
    (p : verify f (j+n) r=true) : verify f j (n+r)=true := by
  induction n generalizing j with
  | zero => simpa using p
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at h
    rw [Nat.succ_add,verify,Bool.and_eq_true]
    exact ⟨h.1,ih h.2 (by rw [show j+1+n=j+(n+1) by omega];exact p)⟩

def Table.all (a : Table) (f : Nat → Bool) := verify (fun i => f (a.key i)) 0 a.count

theorem Table.test {f : Nat → Bool} {x : Nat} (h : a.all f=true)
    (m : a.has x=true) : f x=true := by
  simp only [Table.has,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at m
  exact m.2 ▸ entry (f:=fun i => f (a.key i)) h (Nat.zero_le _) (by
    rw [Nat.zero_add];exact m.1)

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
