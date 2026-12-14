import Rule30.CompassRingProbe

/-!
A single input-independent list of dates and comparison bits suffices
to find the first one after a positive run of zeros. The next symbol
or the end is tested using only the absolute column. No length, tape
prefix or launch times are supplied to this test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open Pulse (Word)
open CTS (next initial)

def zeros (n : Nat) := List.replicate n false

theorem size (n : Nat) : (zeros n).length=n := List.length_replicate

theorem more (n : Nat) : zeros (n+1)=zeros n++[false] :=
  List.replicate_succ'

def keep (z : Trace) (n : Nat) := compareAt z (zeros n) false false

def past (z : Trace) (n : Nat) :=
  (head z == some false) && (List.range n).all (keep z)

def stop (z : Trace) (n : Nat) := past z n && !keep z n

def one (z : Trace) (n : Nat) := stop z n && compareAt z (zeros n) false true

theorem kept (n : Nat) (v : Word) :
    keep (read (zeros n++false::v)) n=true ↔ v.head?=some false := by
  rw [←following (zeros n) false v,keep,successor]
  split <;> simp_all <;> split <;> simp

theorem longer (z : Trace) (n : Nat) :
    past z (n+1)=true ↔ past z n=true ∧ keep z n=true := by
  simp [past,List.range_succ,and_assoc]

theorem leading (w : Word) (n : Nat) :
    past (read w) n=true ↔ ∃ v : Word, w=zeros n++false::v := by
  induction n generalizing w with
  | zero =>
    rw [past,first]
    cases w with
    | nil => simp [zeros]
    | cons b w => cases b <;> simp [zeros]
  | succ n ih =>
    rw [longer,ih,more]
    simp only [List.append_assoc,List.singleton_append]
    constructor
    · rintro ⟨⟨v,rfl⟩,u⟩
      rw [kept] at u
      cases v with
      | nil => contradiction
      | cons b v =>
        have h : b=false := Option.some.inj u
        exact ⟨v,by rw [h]⟩
    rintro ⟨v,rfl⟩
    exact ⟨⟨_,rfl⟩,(kept ..).mpr rfl⟩

theorem firstOne (w : Word) (n : Nat) :
    one (read w) n=true ↔ ∃ v : Word, w=zeros n++false::true::v := by
  have recognize (z : Trace) :
      one z n=true ↔ past z n=true ∧ successor z (zeros n) false=some true := by
    unfold one stop keep successor
    cases compareAt z (zeros n) false false <;>
      cases compareAt z (zeros n) false true <;> simp
  rw [recognize,leading]
  constructor
  · rintro ⟨⟨v,rfl⟩,a⟩
    rw [following] at a
    cases v with
    | nil => contradiction
    | cons b v =>
      have h : b=true := Option.some.inj a
      exact ⟨v,by rw [h]⟩
  rintro ⟨v,rfl⟩
  exact ⟨⟨_,rfl⟩,following ..⟩

theorem uniqueStop {z : Trace} {n k : Nat} (a : stop z n=true) (b : stop z k=true) :
    n=k := by
  simp only [stop,past,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    List.mem_range] at a b
  rcases Nat.lt_trichotomy n k with h|h|h
  · exact Bool.noConfusion (a.2.symm.trans (b.1.2 _ h))
  · exact h
  exact Bool.noConfusion (b.2.symm.trans (a.1.2 _ h))

def report (z : Trace) (n : Nat) := one z n && decide (n%3=1)

/-- This one-sided report is sound on every input. -/
theorem sound {w : Word} {n : Nat} (a : report (read w) n=true) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) := by
  rw [report,Bool.and_eq_true,decide_eq_true_eq,firstOne] at a
  obtain ⟨⟨v,rfl⟩,r⟩ := a
  let k := n/3
  rw [show n=3*k+1 by unfold k;omega]
  clear r
  induction k with
  | zero => exact ⟨2,rfl,rfl⟩
  | succ k ih =>
    rw [show 3*(k+1)+1=3*k+1+1+1+1 by omega,zeros,List.replicate_succ,
      List.replicate_succ,List.replicate_succ,List.cons_append,
      List.cons_append,List.cons_append,Window.pad]
    exact ih

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
