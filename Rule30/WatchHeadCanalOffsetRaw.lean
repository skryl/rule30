import Rule30.WatchHeadCanalOffsetCode

/-! The time shift is the genuine launch offset of the new raw
tape. All earlier commands are parsed and every later state agrees
after the end of the initial pass. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Focus.Path (state)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits) (a : xs.length=armSize n) (p : domain n w)
include a p

theorem observer :
    let q := clock n xs w
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace n xs w a p).sound.trans ((clock n xs w).rawObserver (p:=target) (w:=put n xs w)
    (loaded n xs w) (initialRank n xs w a p))

theorem reports (i : Nat) :
    (clock n xs w).RawReport (shape program) 3 i 0 ↔ Mark (state program w i) :=
  (((clock n xs w).rawMarkedStep (p:=target) (loaded n xs w)
    ((clock n xs w).start (p:=program) (w:=put n xs w) (initialRank n xs w a p)) i).symm).trans
    (marks n xs w a p i)

theorem paths (i : Nat) (h : w=intact n → i≤index n) :
    Couple.Path target (put n xs w) i := by
  induction i with
  | zero => intro j l;omega
  | succ i ih =>
    have z := ih (fun e => Nat.le_of_lt (h e))
    intro j l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
    · refine ⟨steady n xs w a p j z,?_⟩
      intro u
      have e := (source n xs w a p).mp ⟨j,u⟩
      have f := (marks n xs w a p j).mp u
      have k := h e
      rw [e] at f
      exact (path n j k).2 f
    exact z j g

theorem advancing (i : Nat) (h : w=intact n → i≤index n) :
    let q := clock n xs w
    let x := state program (put n xs w) i
    let u := Focus.Path.elapsed program (put n xs w) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=Focus.Path.elapsed program (put n xs w) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded n xs w) (initialRank n xs w a p)
  have v := paths n xs w a p i h
  intro j l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
  · exact steady n xs w a p j v
  exact v.live _ g

theorem atContact : (clock n xs w).E+ageAt n xs=launch 0 w+age n := by
  rw [initialRank n xs w a p,launchAt n xs w a p,Nat.add_assoc,rankHeld n xs a]

theorem parsedAt (j : Nat) (u : Bits) :
    let q := clock n xs w
    q.parse (q.row (ageAt n xs)) j u=
      (Pivot.clock n w).parse ((Pivot.clock n w).row (age n)) j u := by
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [Rotor.Front.Pair.Compass.Queue.Fast.Clock.parse,(clock n xs w).test,
      Rotor.Front.Pair.Compass.Queue.Fast.Clock.parse,(Pivot.clock n w).test,atContact n xs w a p]
  rfl

omit p in
theorem generatedFirst :
    let q := clock n xs (intact n)
    q.RawReport (shape program) 3 (index n) 0 ∧
    (∀j<index n,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 (index n) (ageAt n xs) ∧
    q.Mark program.size 3 (q.row (ageAt n xs)) := by
  have p : domain n (intact n) := .inl (.inl rfl)
  have d := initialRank n xs _ a p
  have r := (reports n xs _ a p _).mpr (marked n)
  refine ⟨r,fun j h e => (path n j h).2 ((reports n xs _ a p j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded n xs _) r
  have b := g.edge (w:=put n xs (intact n)) d
  change launch 0 (put n xs (intact n))+u=launch (address n)
    (state program (put n xs (intact n)) (index n)).tape at b
  rw [laterSame n xs _ a p (index n) (by simp only [index];omega),generated] at b
  have e : (clock n xs (intact n)).E+ageAt n xs=rank n :=
    (atContact n xs _ a p).trans (arrival n)
  rw [d] at e
  have h : u=ageAt n xs := Nat.add_left_cancel (b.trans e.symm)
  rw [←h]
  exact ⟨g,z⟩

end Rule30.SparseTag.Square.Offset
