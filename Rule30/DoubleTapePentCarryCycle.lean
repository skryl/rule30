import Rule30.DoubleTapePentCarryStrike

/-!
Three repeating command polarities on a single ultimately periodic
row. Pulses at phases 0 and 1, alternating arithmetic at phases 1
and 2. Editing one actual data output in any round reverses every
future remote instruction and all subsequent opening reports.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Cycle
open Rotor.Front.Pulse (eventuallyRepeats)
open Rewrite.Watch (Ready)
set_option Elab.async false

def flow : Flow := ⟨fun _ => Edit.zero 9,fun i => decide (i%3≠0)⟩
def row (q : Bool) := Rewrite.Watch.input 4 flow.program q
def alarm := Rewrite.Watch.alarm 4
def input (i : Nat) := run (row false) (9694*i)
def bit (i : Nat) := decide (i%3=2)

theorem fits : flow.fits 4 := by
  intro i
  change 807+(Edit.zero 9).time≤1212*4
  rw [Edit.time]
  decide

theorem repeat3 (j : Nat) : flow.program (j+3)=flow.program j := by
  simp [Flow.program,flow,Nat.add_mod]

theorem periodic (q : Bool) : eventuallyRepeats (row q) :=
  Rewrite.Watch.periodic 4 flow.valid q 0 3 (by decide) fun j _ => repeat3 j

theorem blank (q : Bool) (j : Int) (h : 22≤j) : row q j=false :=
  Rewrite.Watch.blank 4 _ q j h

theorem single (j : Int) : row false j≠row true j ↔ j= -2 := Rewrite.Watch.single _ _ _

theorem interval (i : Nat) : Rewrite.Watch.period 4 flow.program i=9694 := by
  rw [Rewrite.Watch.period,Flow.program,Chunk.period]
  change 5656+(Edit.zero 9).time=_
  rw [Edit.time]

theorem clock (n : Nat) : Rewrite.Watch.clock 4 flow.program n=9694*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rewrite.Watch.clock,interval,ih,Nat.mul_succ]

theorem suffix (i n : Nat) :
    Rewrite.Watch.clock 4 (Rewrite.Watch.tail flow.program i) n=9694*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Rewrite.Watch.clock,show Rewrite.Watch.period 4 (Rewrite.Watch.tail flow.program i) n=9694
      from interval (i+n),ih,Nat.mul_succ]

theorem phase (q : Bool) (i : Nat) : Rewrite.state flow.program q i=(q ^^ bit i) := by
  induction i with
  | zero => exact (Bool.xor_false q).symm
  | succ i ih =>
    rw [Rewrite.Watch.tick,ih,Flow.program,Chunk.active_next,Chunk.charge,
      Two.Feedback.Five.PairLatch.exact_borrow]
    change (!((!((decide (i%3≠0)) ^^ (q ^^ bit i))) && true))=(q ^^ bit (i+1))
    have d : decide ((i+1)%3=2)=decide (i%3=1) := by
      apply decide_eq_decide.mpr
      omega
    rw [bit,bit,d]
    rcases (by omega : i%3=0 ∨ i%3=1 ∨ i%3=2) with e|e|e <;>
      rw [e] <;> cases q <;> decide

theorem ready (q : Bool) (i : Nat) : Ready 4 flow.program i (run (row q) (9694*i)) (q ^^ bit i) := by
  rw [←clock,←phase]
  exact Rewrite.Watch.execute _ flow.valid _ _

theorem pulse (q : Bool) (t : Nat) : alarm.fires (run (row q) t) ↔
    ∃ i, t=9694*i ∧ bit i=q := by
  rw [row,alarm,Rewrite.Watch.report fits.limit]
  apply exists_congr
  intro i
  rw [clock,phase]
  cases q <;> cases bit i <;> simp

theorem command (q : Bool) (i : Nat) :
    run (row q) (9694*i+5666) (-12)=(q ^^ bit (i+1)) := by
  have a := Rewrite.Watch.command_bit 4 flow.valid q i
  rw [clock] at a
  rw [←phase,Rewrite.Watch.tick,Flow.program,Chunk.active_next,Chunk.charge,
    Two.Feedback.Five.PairLatch.exact_borrow]
  change run _ _ _=(!((!(flow.digit i ^^ Rewrite.state flow.program q i)) && true))
  rw [Bool.and_true,Bool.not_not]
  exact a

theorem word (q : Bool) (i : Nat) :
    let z := run (row q) (9694*i+5666)
    let b := !(q ^^ bit (i+1))
    (Edit.zero 9).source z=[false,false] ∧ (Edit.zero 9).result z=[b,b] := by
  obtain ⟨a,d⟩ := (ready q i).launch
  have r := Chunk.natural (u:=Edit.zero 9) (d:=flow.digit i) a d
  have v := command q i
  rw [run_add,show 5666=Rewrite.Watch.wait 4+(Edit.zero 9).delay by decide,run_add] at v
  have e := r.bit.symm.trans v
  have eq : enable (flow.digit i) (q ^^ bit i)=(!(q ^^ bit (i+1))) := by
    rw [←e,Bool.not_not]
  rw [eq] at r
  dsimp only
  rw [run_add,show 5666=Rewrite.Watch.wait 4+(Edit.zero 9).delay by decide,run_add,r.data,r.debit]
  cases q ^^ bit (i+1) <;> decide

def strike (k : Nat) : Flow.Strike flow 4 where
  i := 3*k
  gap := 9
  row := input (3*k)
  atZero := by simp [Flow.program,flow,Edit.op,Nat.mul_mod]
  live := by simpa [bit,Nat.mul_mod] using ready false (3*k)

def editTime (k : Nat) := 9694*(3*k)+5828
def normal (k : Nat) := run (row false) (editTime k)
def altered (k : Nat) := Recurrent.toggle (normal k) (-78)

theorem location (k : Nat) :
    (strike k).normal 3=normal k ∧ (strike k).changed 3=altered k := by
  have a : (strike k).normal 3=normal k := by rw [normal,editTime,run_add];rfl
  refine ⟨a,?_⟩
  rw [altered,←a,Flow.Strike.normal,Flow.Strike.date,run_add]
  rfl

theorem last (k : Nat) : normal k (-78)=true ∧ altered k (-78)=false := by
  rw [←(location k).1,←(location k).2]
  exact (strike k).final_write

theorem clear (i n : Nat) : flow.clear i n := fun _ _ => rfl

theorem delay (k : Nat) : (strike k).delay 3=3866 := by
  change (Edit.zero 9).time-Edit.date 9 3=3866
  rw [Edit.time]
  decide

theorem contact (k n : Nat) (z : Row) :
    (strike k).contact 3 n z=run z (3866+9694*n+5666) := by
  rw [Flow.Strike.contact,Flow.contact,Flow.opening,suffix,delay]
  rfl

theorem commands (k n : Nat) : run (normal k) (3866+9694*n+5666) (-12)≠
    run (altered k) (3866+9694*n+5666) (-12) := by
  have e := ((strike k).commands 3 n).mpr (clear _ _)
  rw [contact,contact,(location k).1,(location k).2] at e
  exact e

theorem data (k n : Nat) :
    let t := 3866+9694*n+5666
    let u := Edit.zero 9
    u.source (run (normal k) t)=u.source (run (altered k) t) ∧
    u.result (run (normal k) t)≠u.result (run (altered k) t) := by
  have e := (strike k).data 3 n
  dsimp only at e
  rw [contact,contact,(location k).1,(location k).2] at e
  exact ⟨e.1,e.2.mpr ⟨by intro h;contradiction,clear _ _⟩⟩

theorem differences (k t : Nat) :
    (¬(alarm.fires (run (normal k) t) ↔ alarm.fires (run (altered k) t))) ↔
      ∃ n : Nat, t=3866+9694*n := by
  rw [←(location k).1,←(location k).2]
  refine ((strike k).pulse fits 3 t).trans ?_
  apply exists_congr
  intro n
  rw [and_iff_left (clear _ _),Flow.Strike.distance,Flow.opening,suffix,delay]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Cycle
