import Rule30.CompassBellApertureSevenSoundFormula
import Rule30.CompassBellApertureSevenSoundSwitch
import Rule30.CompassBellApertureSevenSoundLate

/-! A single simulation for the entire Tide promise. The first
marked Queue command contains the first stationary alarm. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Extended
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag

def sim : Simulation (@CTS.next SparseTag.program) SparseTag.target.marked alarmBit where
  Rel s x := ∃xs n,(pair xs n).sim.Rel s x
  finish := by
    rintro s x ⟨xs,n,h⟩ g
    exact (pair xs n).sim.finish h g
  advance := by
    rintro s x ⟨xs,n,h⟩ g
    obtain ⟨u,l,v,w⟩ := (pair xs n).sim.advance h g
    exact ⟨u,l,⟨xs,n,v⟩,w⟩

variable (xs : Bits) (n : Nat) (b : Bool)

theorem initialized :
    sim.Rel (CTS.initial SparseTag.program (Tide.raw xs n b)) (code.row (Tide.raw xs n b)) := by
  rw [encoded]
  exact ⟨xs,n,(pair xs n).init b⟩

theorem verdict : alarmBit.eventually (code.row (Tide.raw xs n b)) ↔ b=true :=
  (sim.correct (initialized xs n b)).symm.trans (Tide.source xs n b)

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (Tide.raw xs n b) ↔ alarmBit.eventually (code.row (Tide.raw xs n b))) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular L := by
  apply Tide.nonregular xs d hd
  exact fun n l b => (h n l b).trans (verdict xs n b)

theorem ordinal (i : Nat) (h : b=true → i≤Tide.index xs.length n) :
    let q := pair xs n
    let w := Tide.raw xs n b
    let c := q.clock b
    let x := code.row w
    (c.RawReport (Fast.shape prog) 3 i 0 ↔ Mark (Focus.Path.state SparseTag.program w i)) ∧
    (c.RawReport (Fast.shape prog) 3 i 0 ↔
      ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ alarmBit.fires (run x t)) := by
  dsimp only
  rw [encoded]
  exact ⟨(pair xs n).reports b h,(pair xs n).command h⟩

theorem live :
    let q := pair xs n
    let c := q.clock false
    (∀i,¬c.RawReport (Fast.shape prog) 3 i 0) ∧
    (∀i,∃j≥i,Tide.writes (q.tape false j)) ∧
    (∀i,q.stateAt false i=Envelope.copy SparseTag.target (q.tape false i)) ∧
    (∀j,Ongoing (view c.x j)) := by
  let q := pair xs n
  have a (i : Nat) : q.Live false i := fun e => by contradiction
  refine ⟨fun i h => (Tide.sustained xs n i).2 ((q.reports false (a i)).mp h),
    Tide.recurring xs n,fun i => q.copyAt false (a i),?_⟩
  exact fun j => Shell.ongoing (Shell.across (q.entered false) j)

theorem works :
    let q := pair xs n
    let w := Tide.raw xs n true
    let c := q.clock true
    let x := code.row w
    let k := Tide.index xs.length n
    let t := 128*Tide.time xs n
    x=c.x ∧ c.Loaded prog ∧ sim.Rel (CTS.initial SparseTag.program w) x ∧
    c.RawReport (Fast.shape prog) 3 k 0 ∧ (∀i<k,¬c.RawReport (Fast.shape prog) 3 i 0) ∧
    c.Mark 14 3 (c.row (Tide.age xs n)) ∧
    c.tap (3*k+1)+↑t=q.port ∧ run x t q.port=true ∧
    (∀j≤t,t<Shell.date t j ∧ Shell.date t j<q.start true (k+1) ∧
      Break (view x j) (Shell.date t j)) ∧
    ∀j,Landing.InPhase (view (q.edit true) j) t := by
  let q := pair xs n
  have r := q.first
  have p := q.signal true
  have a : q.time=128*Tide.time xs n := sameTime xs n
  have l : q.age=Tide.age xs n := age xs n
  rw [l] at r
  rw [a] at p
  refine ⟨encoded xs n true,q.loaded true,initialized xs n true,r.1,r.2.1,r.2.2.2,p.1,?_,?_,?_⟩
  · rw [encoded];exact p.2
  · intro j h
    have g := inside xs n j h
    have e : q.start true (Tide.index xs.length n)=128*Tide.time xs n := q.markedTime.trans a
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) g.1,g.2⟩
  rw [←a]
  exact q.protectedAll

end Rule30.Watched.Control.Seven.Edge.Sound.Extended
