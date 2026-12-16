import Rule30.QueueVetoAlarm

/-! A finite proof method for the first occurrence of a double low.
If the known strip ends too early, branch on one more initial cell.
No branch depends on an observed trajectory at runtime. -/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

open Plan.Packed

def record (x : Row) (j : Int) (p : Bool) : Nat → Prop
  | 0 => (p || x j)=false ∧ x (j+1)=true ∧ x (j+2)=true
  | n+1 => (p || x j)=true ∧ record (step x) j (x j) n

def double (z : Nat × Nat) (i : Nat) (p : Bool) : Nat → Bool
  | 0 => decide (i+2<z.1) && (!(p || z.2.testBit i) &&
      (z.2.testBit (i+1) && z.2.testBit (i+2)))
  | n+1 => decide (i<z.1) && (p || z.2.testBit i) &&
    double (slice z) (i-1) (z.2.testBit i) n

variable {i d : Nat} {z : Nat × Nat} {p : Bool}

theorem scan (h : Has x b z.1 z.2) (l : t≤i) (a : double z i p t=true) :
    record x (b+↑i) p t := by
  induction t generalizing x b z i p with
  | zero =>
    simp only [double,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at a
    rw [record,show b+↑i+1=b+↑(i+1:Nat) by omega,show b+↑i+2=b+↑(i+2:Nat) by omega,
      ←h i (by omega),←h (i+1) (by omega),←h (i+2) a.1]
    exact a.2
  | succ t ih =>
    rw [double,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
    rw [record,←h i a.1.1]
    refine ⟨a.1.2,?_⟩
    rw [show b+↑i=b+1+↑(i-1:Nat) by omega]
    exact ih (advance h) (by omega) a.2

def extra (z : Nat × Nat) (q : Bool) : Nat × Nat :=
  (z.1+1,join 1 z.1 z.2 q.toNat)

def inspectPair (z : Nat × Nat) (i t : Nat) : Nat → Bool
  | 0 => double z i true t
  | n+1 => double z i true t ||
    (inspectPair (extra z false) i t n && inspectPair (extra z true) i t n)

theorem tested (h : Has x b z.1 z.2) (l : t≤i) (a : inspectPair z i t d=true) :
    record x (b+↑i) true t := by
  induction d generalizing z with
  | zero => exact scan h l a
  | succ d ih =>
    rw [inspectPair,Bool.or_eq_true,Bool.and_eq_true] at a
    rcases a with u|⟨f,g⟩
    · exact scan h l u
    let y := x (b+↑z.1)
    have k : Has x (b+↑z.1) 1 y.toNat := by
      intro j r
      rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
      change y.toNat.testBit 0=y
      cases y <;> decide
    apply ih (z:=extra z y) (h.append k)
    cases y
    · exact f
    exact g

theorem carried (h : record x b p t) :
    run x t (b+1)=true ∧ run x t (b+2)=true := by
  induction t generalizing x p with
  | zero => exact (show (p || x b)=false ∧ _ from h).2
  | succ t ih =>
    rw [record] at h
    rw [show t+1=1+t by omega,run_add]
    exact ih h.2

end Rule30.QueueVeto.Contact
