import Rule30.BobbinLogicTailTrioRelease

/-! A single field waits through an arbitrary sequence of either
history. Split the delay in two and open the next waiting field
between two independently scheduled connectors. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

def trace (w : Word) := w.flatMap mode

theorem traceJoin (v w : Word) : trace (v++w)=trace v++trace w :=
  List.flatMap_append

theorem traceLen (w : Word) : (trace w).length=100*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [trace,List.flatMap_cons,List.length_append,←trace,ih,List.length_cons,
      show (mode b).length=100 by cases b <;> rfl]
    omega

theorem idleBank (w : Word) (v : Tape) :
    Sends (trace w) (pack v) (trace w) (pack v) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact (parked b v).thenRun ih

def timer : Nat → Tape → Tape
  | 0,u => u
  | m+1,u => timer (m/2) start ++ pack (timer (m-m/2) u) ++ timer (m/2) stop
termination_by n => n
decreasing_by all_goals omega

theorem divide (w : Word) (n : Nat) (l : n<w.length) :
    ∃x b y, w=x++b::y ∧ x.length=n := by
  have i := List.take_append_drop n w
  have k : (w.take n).length=n := by rw [List.length_take];omega
  cases e : w.drop n with
  | nil =>
    have j := List.length_drop (i:=n) (l:=w)
    rw [e,List.length_nil] at j
    omega
  | cons b y =>
    rw [e] at i
    exact ⟨_,b,y,i.symm,k⟩

theorem service (n : Nat) (u : Tape) (w : Word) (l : w.length=n) :
    Sends (trace w) (timer n u) (trace w) u := by
  induction n using Nat.strongRecOn generalizing u w with
  | ind n ih =>
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff.mp l,timer]
      exact ⟨rfl,rfl⟩
    | succ m =>
      obtain ⟨x,b,y,rfl,j⟩ := divide w (m/2) (by omega)
      rw [List.length_append,List.length_cons] at l
      have a := ih (m/2) (by omega) start x j
      have z := ih (m/2) (by omega) stop x j
      have c := ih (m-m/2) (by omega) u y (by omega)
      have t := ((a.join (idleBank x (timer (m-m/2) u))).join z)
      rw [timer,traceJoin]
      exact t.thenRun ((emit b _).thenRun c)

def allowance := start.length + stop.length + 4

theorem doubled (k n : Nat) (l : n<2^k) (u : Tape) :
    (timer n u).length≤8^k*(allowance+u.length) := by
  induction k generalizing n u with
  | zero =>
    rw [show n=0 by omega,timer,Nat.pow_zero,Nat.one_mul]
    omega
  | succ k ih =>
    have h : 1≤8^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at l
    cases n with
    | zero =>
      rw [timer]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    | succ m =>
      have a := ih (m/2) (by omega) start
      have b := ih (m/2) (by omega) stop
      have c := ih (m-m/2) (by omega) u
      have d := packSize (timer (m-m/2) u)
      rw [timer,List.length_append,List.length_append,Nat.pow_succ,Nat.mul_comm _ 8,
        Nat.mul_assoc]
      simp only [allowance,Nat.mul_add,Nat.mul_one] at a b c ⊢
      omega

/-- Wait for the last step before opening this payload. Only the
two fixed connectors are delayed recursively. -/
def later : Nat → Tape → Tape
  | 0,u => u
  | n+1,u => timer n start ++ pack u ++ timer n stop

theorem deliver (n : Nat) (u : Tape) (w : Word) (l : w.length=n) :
    Sends (trace w) (later n u) (trace w) u := by
  cases n with
  | zero =>
    rw [List.length_eq_zero_iff.mp l,later]
    exact ⟨rfl,rfl⟩
  | succ n =>
    obtain ⟨x,b,y,rfl,j⟩ := divide w n (by omega)
    rw [List.length_append,List.length_cons] at l
    have a := service n start x j
    have c := service n stop x j
    have f := ((a.join (idleBank x u)).join c).thenRun (emit b u)
    rw [List.length_eq_zero_iff.mp (show y.length=0 by omega),traceJoin,
      show trace [b]=mode b from List.append_nil _]
    exact f

theorem laterSize (k n : Nat) (l : n≤2^k) (u : Tape) :
    (later n u).length ≤ 5*u.length+4*8^k*allowance := by
  cases n with
  | zero => rw [later];omega
  | succ m =>
    have a := doubled k m l start
    have b := doubled k m l stop
    have c := packSize u
    rw [later,List.length_append,List.length_append, Nat.mul_assoc 4]
    have h : 1≤8^k := Nat.pow_pos (by decide)
    simp only [allowance,Nat.mul_add] at a b ⊢
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
