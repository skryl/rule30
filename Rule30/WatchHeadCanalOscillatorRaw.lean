import Rule30.WatchHeadCanalOscillatorSimulation

/-! The same raw Queue trajectory with a common western receiver.
The first moving mark and the physical inscription are connected
by the actual cell of the loaded Fast clock. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

set_option maxRecDepth 4500
variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem observer :
    let q := clock B xs n b a
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace B xs n b a).sound.trans ((clock B xs n b a).rawObserver
    (p:=target) (w:=raw xs n b) (loaded B xs n b a) rfl)

theorem advancing (i : Nat) (h : b=true → i≤index xs.length n) :
    let q := clock B xs n b a
    let x := state program (raw xs n b) i
    let u := elapsed program (raw xs n b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (raw xs n b) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded B xs n b a) (w:=raw xs n b) rfl
  intro j l
  cases b
  · exact (sustained xs n j).1
  have a := h rfl
  exact steady xs n true j (fun k p => path xs n k (by omega))

theorem reports (i : Nat) :
    (clock B xs n b a).RawReport (shape program) 3 i 0 ↔ Mark (state program (raw xs n b) i) :=
  ((clock B xs n b a).rawMarkedStep (p:=target) (loaded B xs n b a)
    ((clock B xs n b a).start (p:=program) (w:=raw xs n b) rfl) i).symm

theorem positiveRank :
    (clock B xs n true a).E+age xs n=launch (address xs.length n) (Ratio.payload n) :=
  arrival xs n

theorem hit (j : Nat) (w : Bits) :
    let q := clock B xs n true a
    q.parse (q.row (age xs n)) j w=true ↔ j=address xs.length n ∧ w=Ratio.payload n :=
  (clock B xs n true a).parsed (positiveRank B xs n a) j w

theorem miss (j : Nat) (c : Bool) (w : Bits) :
    let q := clock B xs n false a
    q.parse (q.row (age xs n)) j (c::w)=false :=
  Strike.Bad.excludes (c:=clock B xs n false a) (n:=age xs n) (noTape xs n) j c w

theorem first :
    let q := clock B xs n true a
    let i := index xs.length n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 i (age xs n) ∧ q.Mark program.size 3 (q.row (age xs n)) := by
  have r := (reports B xs n true a _).mpr (marked xs n)
  refine ⟨r,fun j h e => (path xs n j h).2 ((reports B xs n true a j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded B xs n true a) r
  have a := g.edge (w:=raw xs n true) rfl
  change entry xs n true+u=launch (address xs.length n)
    (state program (raw xs n true) (index xs.length n)).tape at a
  rw [generated] at a
  have h : u=age xs n := Nat.add_left_cancel (a.trans (arrival xs n).symm)
  rw [←h]
  exact ⟨g,z⟩

theorem qualified :
    let q := clock B xs n b a
    q.Mark program.size 3 (q.row (age xs n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((miss B xs n a j true v).symm.trans g))
    intro h;cases h
  exact iff_of_true (first B xs n a).2.2.2 rfl

theorem erased :
    let q := clock B xs n true a
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock B xs n true a) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank B xs n a)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

end Rule30.SparseTag.Tide.Beat
