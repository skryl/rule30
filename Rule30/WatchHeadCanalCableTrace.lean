import Rule30.WatchHeadCanalCableCurtain

/-! The same raw Queue trajectory with a common western receiver.
The first moving mark and the physical inscription are connected
by the actual cell of the loaded Fast clock. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

variable (xs : Bits) (n : Nat) (b : Bool)

private theorem linked (q : Cable.Link) : q.clock.x=q.physical := rfl

theorem actual : (clock xs n b).x=start xs n b := linked _

theorem trace : Record.Trace (raw xs n b) (clock xs n b) := by
  have z := (result xs n b).trans (source xs n b).symm
  rw [←actual] at z
  refine ⟨loaded ..,rfl,rfl,steady xs n b,?_,z⟩
  intro u l
  rw [actual]
  rw [length] at l
  have a := room (size xs.length n)
  have g := history xs n b u
  intro f
  have e := (g.mp f).1
  unfold report Sluice.report at e
  omega

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw xs n b)) (code.row (raw xs n b)) := by
  rw [encoded,←actual]
  exact (trace xs n b).initial

theorem reports (i : Nat) :
    (clock xs n b).RawReport (shape program) 3 i 0 ↔ Mark (state program (raw xs n b) i) :=
  ((clock xs n b).rawMarkedStep (p:=target) (loaded xs n b)
    ((clock xs n b).start (p:=program) (w:=raw xs n b) rfl) i).symm

theorem positiveRank :
    (clock xs n true).E+age xs n=launch (address xs.length n) (Ratio.payload n) :=
  arrival xs n

theorem hit (j : Nat) (w : Bits) :
    let q := clock xs n true
    q.parse (q.row (age xs n)) j w=true ↔ j=address xs.length n ∧ w=Ratio.payload n :=
  (clock xs n true).parsed (positiveRank xs n) j w

theorem miss (j : Nat) (c : Bool) (w : Bits) :
    let q := clock xs n false
    q.parse (q.row (age xs n)) j (c::w)=false :=
  Strike.Bad.excludes (c:=clock xs n false) (n:=age xs n) (noTape xs n) j c w

theorem first :
    let q := clock xs n true
    let i := index xs.length n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 i (age xs n) ∧ q.Mark program.size 3 (q.row (age xs n)) := by
  have r := (reports xs n true _).mpr (marked xs n)
  refine ⟨r,fun j h e => (path xs n j h).2 ((reports xs n true j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded xs n true) r
  have a := g.edge (w:=raw xs n true) rfl
  change entry xs n true+u=launch (address xs.length n)
    (state program (raw xs n true) (index xs.length n)).tape at a
  rw [generated] at a
  have h : u=age xs n := Nat.add_left_cancel (a.trans (arrival xs n).symm)
  rw [←h]
  exact ⟨g,z⟩

theorem qualified :
    let q := clock xs n b
    q.Mark program.size 3 (q.row (age xs n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss xs n j true v).symm.trans g))
    intro h;cases h
  exact iff_of_true (first xs n).2.2.2 rfl

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (raw xs n b) ↔ detector.eventually (code.row (raw xs n b))) :
    ¬regular L := by
  apply nonregular xs d hd
  intro n l b
  rw [h n l b,encoded,result]

end Rule30.SparseTag.Tide.Fixed
