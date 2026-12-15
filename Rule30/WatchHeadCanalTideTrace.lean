import Rule30.WatchHeadCanalTideCode

/-! Both branches implement a positive-duration simulation.
In particular the equal-arm branch continues through arbitrarily
many actual tag commands without a stationary false alarm. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch silent)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem steady (i : Nat) (p : Couple.Path target (raw xs n b) i) :
    ¬CTS.halted (state program (raw xs n b) i) := by
  cases b
  · exact (sustained xs n i).1
  intro f
  have h := marked xs n
  by_cases l : index xs.length n<i
  · exact (p _ l).2 h
  rw [state,show index xs.length n=i+(index xs.length n-i) by omega,Focus.Path.plus] at h
  exact silent (p:=target) f _ h

theorem trace : Record.Trace (raw xs n b) (clock xs n b) := by
  have g := detects xs n b
  rw [encoded] at g
  refine ⟨loaded ..,rfl,rfl,steady xs n b,?_,g⟩
  intro u l
  rw [length] at l
  exact Sluice.before _ _ (y:=physical xs n b) (Nat.le_of_lt (window xs n).2)
    (waiting xs n b) (Nat.le_trans l (Nat.le_of_lt (room _)))

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw xs n b)) (code.row (raw xs n b)) := by
  rw [encoded]
  exact (trace xs n b).initial

theorem observer :
    let q := clock xs n b
    detector.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace xs n b).sound.trans ((clock xs n b).rawObserver
    (p:=target) (w:=raw xs n b) (loaded xs n b) rfl)

theorem reports (i : Nat) :
    (clock xs n b).RawReport (shape program) 3 i 0 ↔ Mark (state program (raw xs n b) i) :=
  ((clock xs n b).rawMarkedStep (p:=target) (loaded xs n b)
    ((clock xs n b).start (p:=program) (w:=raw xs n b) rfl) i).symm

theorem advancing (i : Nat) (h : b=true → i≤index xs.length n) :
    let q := clock xs n b
    let x := state program (raw xs n b) i
    let u := elapsed program (raw xs n b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (raw xs n b) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded xs n b) (w:=raw xs n b) rfl
  intro j l
  cases b
  · exact (sustained xs n j).1
  have a := h rfl
  exact steady xs n true j (fun k p => path xs n k (by omega))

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

end Rule30.SparseTag.Tide
