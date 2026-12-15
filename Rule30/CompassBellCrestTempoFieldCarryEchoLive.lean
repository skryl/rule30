import Rule30.CompassBellCrestTempoFieldCarryEchoReport

/-! One decoder reads all input bits, another reads all marked commands.
A report completes 613 ticks after the corresponding physical second head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
open Pulse (Word)
open Recur
open Choral


open Lilt (pulse)
open Peal (deck atTurn)

variable {w : Word} {n k t : Nat} {m : Menu} {r : Nat → Row}

theorem live (w : Word) : Pattern (run (programRow w)) (emits (channel w) false) :=
  installed _ _

theorem input (w : Word) (n : Nat) : channel w (atTurn n)=w[n]?.getD false :=
  Peal.bit _ _

theorem bit (w : Word) (n : Nat) : channel w (atTurn n)=true ↔ w[n]?=some true := by
  rw [input]
  cases w[n]? with
  | none => decide
  | some b => cases b <;> decide

theorem stream (w : Word) (t : Nat) :
    Lilt.missed (run (programRow w)) t ↔ ∃n,w[n]?=some true ∧ packet n t := by
  simp only [all (live w) (coded w) t,bit]

theorem data (w : Word) (n i : Nat) (h : i<3) :
    Lilt.missed (run (programRow w)) (Lilt.clock n+period*i) ↔ w[n]?=some true := by
  rw [show Lilt.clock n+period*i=pulse (atTurn n+i) by unfold Lilt.clock pulse period;omega]
  exact (content (live w) (coded w) (n:=n) (by unfold slot;omega)).trans (bit w n)

theorem marked (w : Word) (k : Nat) :
    joint (channel w) k ↔ Choral.raw (programRow w) k=true := by
  rw [programRow,Choral.read]
  rfl

theorem raw (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔
      ∃k,t=pulse k ∧ Choral.raw (programRow w) k=true := by
  simp only [exact (live w) (coded w),marked]

theorem source (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔
      ∃k,t=pulse k ∧ Peal.marked w (Chime.date (deck w) k+1) := by
  rw [raw]
  simp only [programRow,Choral.marked]
  rfl

theorem latency (g : Choral.raw (programRow w) k=true) :
    pulse k=Choral.second (programRow w) k+613 := by
  have p := ((marked _ _).mpr g)
  rw [joint,Bool.and_eq_true,channel] at p
  have u := (Choral.loaded (deck w)).1.live k
  rw [Choral.second,programRow,u.2,(Choral.loaded _).2,p.1]
  rfl

theorem contact (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔
      ∃k,t=Choral.second (programRow w) k+613 ∧ Choral.raw (programRow w) k=true := by
  rw [raw]
  constructor
  · rintro ⟨i,rfl,g⟩
    exact ⟨i,latency g,g⟩
  rintro ⟨i,rfl,g⟩
  exact ⟨i,(latency g).symm,g⟩

theorem later (w : Word) (t : Nat) :
    report (run (programRow w)) t ↔ Recur.Tag.reports (programRow w) (t+31291) := by
  rw [source,programRow,Choral.sameReports,Chime.completes]
  apply exists_congr
  intro k
  rw [Chime.sample]
  exact and_congr (by unfold Chime.finish pulse period;omega) Iff.rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Echo
