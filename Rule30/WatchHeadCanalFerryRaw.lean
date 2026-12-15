import Rule30.WatchHeadCanalFerryCode

/-! The same raw Queue trajectory with a common western receiver.
The first moving mark and the physical inscription are connected
by the actual cell of the loaded Fast clock. -/
namespace Rule30.SparseTag.Tide.Ferry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

set_option maxRecDepth 4500
variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem observer :
    let q := clock B xs n b
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace B xs n b a).sound.trans ((clock B xs n b).rawObserver
    (p:=target) (w:=raw xs n b) (loaded B xs n b) rfl)

omit a in
theorem advancing (i : Nat) (h : b=true → i≤index xs.length n) :
    let q := clock B xs n b
    let x := state program (raw xs n b) i
    let u := Focus.Path.elapsed program (raw xs n b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=Focus.Path.elapsed program (raw xs n b) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded B xs n b) (w:=raw xs n b) rfl
  intro j l
  cases b
  · exact (sustained xs n j).1
  have a := h rfl
  exact steady xs n true j (fun k p => path xs n k (by omega))

omit a in
theorem reports (i : Nat) :
    (clock B xs n b).RawReport (shape program) 3 i 0 ↔ Mark (state program (raw xs n b) i) :=
  ((clock B xs n b).rawMarkedStep (p:=target) (loaded B xs n b)
    ((clock B xs n b).start (p:=program) (w:=raw xs n b) rfl) i).symm

omit a in
theorem first :
    let q := clock B xs n true
    let i := index xs.length n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 i (age xs n) ∧ q.Mark program.size 3 (q.row (age xs n)) := by
  have r := (reports B xs n true _).mpr (marked xs n)
  refine ⟨r,fun j h e => (path xs n j h).2 ((reports B xs n true j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded B xs n true) r
  have a := g.edge (w:=raw xs n true) rfl
  change entry xs n true+u=launch (address xs.length n)
    (state program (raw xs n true) (index xs.length n)).tape at a
  rw [generated] at a
  have h : u=age xs n := Nat.add_left_cancel (a.trans (arrival xs n).symm)
  rw [←h]
  exact ⟨g,z⟩


theorem read : run (physical B xs n b) (time xs n) (point B xs n)=b :=
  contact B xs n b a

theorem healed :
    let y := Fork.cut (clock B xs n true) (address xs.length n+1) (time xs n)
    ∀j,run y j 2=Column.Heartbeat.pulse (time xs n+j) :=
  ((intervention B xs n true a).2.2 rfl).2.2

omit a in
theorem west (ys : Bits) (m : Nat) (c : Bool)
    (t : Nat) (i : Int) (l : t≤tempo B) (h : i<142+72*↑(tempo B)+32*↑t) :
    run (physical B xs n b) t i=run (physical B ys m c) t i := by
  have e : i<Key.address (Cable.Oscillator.count (tempo B))-32*↑(tempo B-t) := by
    unfold Key.address Cable.Oscillator.count Rotor.Front.Pair.Compass.Queue.Flare.gate
    omega
  have p {x : Row} (f : Cable.Oscillator.calibrated x (tempo B)) :
      Base (run x t) (Key.address (Cable.Oscillator.count (tempo B))-32*↑(tempo B-t))
        (37-71*↑(tempo B-t)) := by
    apply Back.past (t:=tempo B-t)
    rw [←run_add,Nat.add_sub_of_le l]
    exact Key.base f
  rw [p (synced B xs n b) i e,p (synced B ys m c) i e]

theorem together (i : Nat) (l : i≤count B xs n) :
    Cable.Ferry.Below (flight B xs n true i) (flight B xs n false i) (cell B xs n i) :=
  fun j h => ((progress B xs n true a i l (Cable.Ferry.natural ..)).1 j h).trans
    ((progress B xs n false a i l (Cable.Ferry.natural ..)).1 j h).symm

end Rule30.SparseTag.Tide.Ferry
