import Rule30.CyclicScanHubParity

/-! A literal finite encoding of the (0,10) input family. The scan carries
the first letter. Duet advances the actual second-pass phase, then Relay
uses that bit and Meter distinguishes recurrence from halting. -/
namespace Rule30.CyclicScan.Hub
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

namespace Parity

def board (w : Word) : Board := ⟨w,[],[(.nor,false)]⟩
def records (d : Bool) : Input := [(d,false)]
def extract : Word → Word
  | a::false::w => a::extract w
  | _ => []
def parse : Word → Board × Bool × Input
  | a::_::w => (board (extract w),false,records a)
  | _ => (board [],false,[])
def install (r : Nat) := code r parse
def row (r : Nat) (d : Bool) (w : Word) := (install r).row (input d w)
def site (r : Nat) (w : Word) := origin r 1 (board w)
def date (r : Nat) (w : Word) := 26*arrival r 1 (board w) false+73
def begins := Gate.stage 1

theorem unpack (w : Word) : extract (w.flatMap Choice.pair++[false,true])=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a::extract (w.flatMap Choice.pair++[false,true])=a::w
    rw [ih]

theorem live (d : Bool) : Gate.survives (records d)=d := by cases d <;> decide

variable (r : Nat) (d : Bool) (w : Word)

theorem loaded : row r d w=seed r (board w) false (records d) := by
  rw [row,install,encoded]
  change seed r (board (extract (w.flatMap Choice.pair++[false,true]))) false (records d)=_
  rw [unpack]

theorem received :
    Entry (run (row r d w) begins) (site r w)
      ((board w).slots (count r 1 (board w)) false) d := by
  have h := handoff r (board w) false (records d)
  rw [live] at h
  rw [loaded];exact h

theorem correct :
    let y := run (row r d w)
    ((∃ i, Meter.alarm y i) ↔ Choice.Stops (start d w)) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ Choice.Stops (start d w) ∧ i=date r w) ∧
    (¬Choice.Stops (start d w) → Meter.Active y) := by
  have h := detector r (board w) false (records d)
  rw [live] at h
  have h0 : (board w).fire false d ↔ Choice.Stops (start d w) := by
    rw [stops]
    change false=true ∨ (!(Duet.fold w d || false))=true ↔ _
    simp
  rw [loaded]
  exact ⟨h.1.trans h0,fun i => (h.2.1 i).trans (and_congr h0 Iff.rfl),
    fun k => h.2.2.2 (mt h0.mp k)⟩

theorem phase (u v : Word) (p : Bool) :
    let w := u++p::v
    let t := begins+9*u.length
    let j := site r w-7*↑u.length
    let y := run (row r d w)
    let source := Choice.atPhase false (generated d w)
    y t (j-9)=p ∧ y (t+2) (j-7)=p ∧ y (t+3) (j-7)=(!p) ∧
      (if y (t+2) (j-7) then [y (t+3) (j-7)] else [])=Choice.lead p ∧
      Choice.move source ((d::u).flatMap Choice.lead).length=
        Choice.atPhase (y t j) ((p::v).flatMap Choice.lead++[true,false]) ∧
      Choice.move source ((d::(u++[p])).flatMap Choice.lead).length=
        Choice.atPhase (y (t+9) (j-7)) (v.flatMap Choice.lead++[true,false]) := by
  let w := u++p::v
  have a := received r d w
  have q := Duet.Entry.inspect (u:=u) (v:=v) (p:=p) a ((board w).ready _ _)
  dsimp only at q ⊢
  simp only [←run_add,←Nat.add_assoc] at q
  obtain ⟨pin,pre,col,record,after⟩ := q
  have z := col 3 (by decide)
  have f : ∀ p e : Bool, (Duet.column p e).testBit 3=(!p) := by decide
  rw [f] at z
  refine ⟨pin,record,z,?_,?_,?_⟩
  · rw [record,z];cases p <;> rfl
  · rw [pre];exact partialRun d u _
  rw [after]
  have h := partialRun d (u++[p]) v
  rw [List.append_assoc,Duet.fold.append,Duet.fold,Duet.fold] at h
  exact h

end Parity

end Rule30.CyclicScan.Hub
