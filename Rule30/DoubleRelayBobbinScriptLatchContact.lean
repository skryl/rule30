import Rule30.DoubleRelayBobbinScriptLatchSignal
import Rule30.DoubleRelayBobbinTrackContactThree

/-! One true detector increment corresponds to one actual low contact. Unbounded increments therefore give contacts at arbitrarily late ordinary times, with the same finite-state reader processing every opening. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Rotor.Front.Pair.Compass
open Track.Contact (Open date site)

def raw (h size d : Nat) (x : Row) (n t : Nat) (m : Reader) :=
  input h (n%size) (!(run x (date d x n t) (site d x n t))) m

/-- An observation uses every opening up to the given command. The
samples are single ordinary Rule 30 cells. No script label, controller
state, generation count or externally selected sampling phase is read. -/
inductive Listens (h size d : Nat) (x : Row) : Nat → Reader → Prop
  | start : Listens h size d x 0 init
  | next {n t m} : Listens h size d x n m → Open size d x n t →
      Listens h size d x (n+1) (raw h size d x n t m)

def Ring (h size d : Nat) (x : Row) (n t : Nat) :=
  ∃m,Listens h size d x n m ∧ Open size d x n t ∧
    m.2.hits < (raw h size d x n t m).2.hits

def Often (h size d : Nat) (x : Row) :=
  ∀T,∃n t,T<date d x n t ∧ Ring h size d x n t

theorem fresh {h size d n t : Nat} {x : Row} (v : Ring h size d x n t) :
    run x (date d x n t) (site d x n t)=false := by
  obtain ⟨m,_,_,a⟩ := v
  cases e : run x (date d x n t) (site d x n t)
  · rfl
  simp [raw,input,e] at a

variable {q : CTS.Program} {w : Word} {n t h : Nat} {m : Reader}
local notation "C" => CTS.initial q w
local notation "X" => Encoding.row (Queue.code q) w
local notation "D" => List.length (Queue.data q)

theorem raw_eq (o : Open q.size D X n t) (h : Nat) (m : Reader) :
    raw h q.size D X n t m = event h (iterateSource CTS.next C n) m := by
  have a : run X (date D X n t) (site D X n t)=false ↔
      (iterateSource CTS.next C n).tape.head?=some true := by
    have e := o.pulse (i:=n%q.size)
    rw [Track.Contact.Pulse,Track.Fires,Track.Active,and_iff_right o,
      and_iff_right rfl,o.phase,and_iff_right rfl] at e
    exact e
  rw [raw,input,event,o.phase]
  cases e : run X (date D X n t) (site D X n t)
  · rw [if_pos (a.mp e)];rfl
  rw [if_neg (fun v => Bool.false_ne_true ((a.mpr v).symm.trans e))]
  rfl

theorem listen (o : Open q.size D X n t) (h : Nat) :
    Listens h q.size D X n (watch h C init n) := by
  induction o with
  | start => exact .start
  | @next n t u o a ih =>
    rw [watch_add _ _ _ n 1,watch,watch,←raw_eq o]
    exact .next ih o

theorem faithful (e : Listens h q.size D X n m) :
    m=watch h C init n := by
  induction e with
  | start => rfl
  | @next n t m e o ih =>
    rw [watch_add _ _ _ n 1,watch,watch,raw_eq o,ih]

theorem reported (v : Ring h q.size D X n t) :
    0 < (watch h C init (n+1)).2.hits := by
  obtain ⟨m,e,o,a⟩ := v
  rw [faithful e,raw_eq o] at a
  rw [watch_add,watch,watch]
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) a

theorem often (v : Accumulates h C init) : Often h q.size D X := by
  intro T
  have a : ∃n,T≤n ∧ (watch h C init n).2.hits < (watch h C init (n+1)).2.hits := by
    apply Classical.byContradiction
    intro e
    have bound (k : Nat) :
        (watch h C init (T+k)).2.hits ≤ (watch h C init T).2.hits := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        exact Nat.le_trans (Nat.le_of_not_gt (fun g => e ⟨T+k,by omega,g⟩)) ih
    obtain ⟨k,a0⟩ := v ((watch h C init T).2.hits+1)
    have a1 := monotone h C (show k≤T+k by omega)
    have a2 := bound k
    omega
  obtain ⟨j,ge,e⟩ := a
  rw [watch_add _ _ _ j 1,watch,watch] at e
  have act : ¬CTS.halted (iterateSource CTS.next C j) := by
    intro a
    unfold CTS.halted at a
    simp [event,a] at e
  obtain ⟨u,o⟩ := Track.Contact.opens act
  refine ⟨j,u,Nat.lt_of_le_of_lt ge o.before,_,listen o h,o,?_⟩
  rwa [raw_eq o]

end Rule30.DoubleRelay.Bobbin.Script.Latch
