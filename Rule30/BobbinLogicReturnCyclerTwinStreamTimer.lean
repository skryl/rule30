import Rule30.BobbinLogicReturnCyclerTwinStreamDormant

/-! A single field waits through an arbitrary sequence of either
history. Split the delay in two and open the next waiting field
between two independently scheduled connectors. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false

def trace (w : Word) := w.flatMap quiet

theorem traceJoin (v w : Word) : trace (v++w)=trace v++trace w :=
  List.flatMap_append

theorem traceLen (w : Word) : (trace w).length=74*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [trace,List.flatMap_cons,List.length_append,←trace,ih,List.length_cons,
      show (quiet b).length=74 by cases b <;> rfl]
    omega

theorem idleBank (w v : Word) :
    Sends (trace w) (bank v) (trace w) (bank v) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact (parked b v).thenRun ih

def timer : Nat → Tape → Tape
  | 0,u => u
  | m+1,u => timer (m/2) openField ++ pack (timer (m-m/2) u) ++ timer (m/2) closeField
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
      have a := ih (m/2) (by omega) openField x j
      have z := ih (m/2) (by omega) closeField x j
      have c := ih (m-m/2) (by omega) u y (by omega)
      have t := ((a.join (idleBank x (Fifo.steer 0 0 (timer (m-m/2) u)))).join z)
      rw [timer,traceJoin]
      exact t.thenRun ((emit b _).thenRun c)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
