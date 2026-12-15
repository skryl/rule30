import Rule30.WatchHeadCanalSquareNoOpen

/-! Raw moves, first generated report, and persistent negatives.
An unmarked tape continues to write despite the missing writers
in its first pass. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Tide (writes)
set_option maxRecDepth 4500

variable (n : Nat) (w : Bits)

theorem observer (p : domain n w) :
    let q := clock n w
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace n p).sound.trans ((clock n w).rawObserver (p:=target) (w:=w) (loaded n w) rfl)

theorem advancing (p : domain n w) (i : Nat) (h : w=intact n → i≤index n) :
    let q := clock n w
    let x := state program w i
    let u := Focus.Path.elapsed program w i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=Focus.Path.elapsed program w (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded n w) (w:=w) rfl
  intro j l
  rcases p with (rfl|⟨k,s,z,rfl⟩)|⟨k,_,rfl⟩
  · have a := h rfl
    exact steady n (.inl (.inl rfl)) j (fun k v => path n k (by omega))
  · exact Square.live n k z (Nat.le_of_lt s) _
  exact live n k _

theorem reports (i : Nat) :
    (clock n w).RawReport (shape program) 3 i 0 ↔ Mark (state program w i) :=
  ((clock n w).rawMarkedStep (p:=target) (loaded n w)
    ((clock n w).start (p:=program) (w:=w) rfl) i).symm

theorem generatedFirst :
    let q := clock n (intact n)
    q.RawReport (shape program) 3 (index n) 0 ∧
    (∀j<index n,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 (index n) (age n) ∧ q.Mark program.size 3 (q.row (age n)) := by
  have r := (reports n (intact n) _).mpr (marked n)
  refine ⟨r,fun j h e => (path n j h).2 ((reports n (intact n) j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded n (intact n)) r
  have a := g.edge (w:=intact n) rfl
  change launch 0 (intact n)+u=launch (address n)
    (state program (intact n) (index n)).tape at a
  rw [generated] at a
  have h : u=age n := Nat.add_left_cancel (a.trans (arrival n).symm)
  rw [←h]
  exact ⟨g,z⟩

theorem parseHigh :
    let q := clock n (intact n)
    ∀j v,q.parse (q.row (age n)) j v=true ↔ j=address n ∧ v=payload n :=
  (clock n (intact n)).parsed (n:=age n) (j:=address n) (u:=payload n) (arrival n)

theorem parsed (p : domain n w) :
    let q := clock n w
    q.Mark program.size 3 (q.row (age n)) ↔ w=intact n := by
  constructor
  · rintro ⟨j,v,_,g⟩
    rcases p with (e|⟨k,h,z,rfl⟩)|⟨k,_,rfl⟩
    · exact e
    · exact False.elim (Bool.false_ne_true
        ((noTape n k z (Nat.le_of_lt h) (q:=clock n _) rfl j true v).symm.trans g))
    exact False.elim (Bool.false_ne_true ((noOpen n k j true v).symm.trans g))
  rintro rfl
  exact (generatedFirst n).2.2.2

private theorem shorter (s : State) (a : ¬CTS.halted s) (u : ¬writes s) :
    (CTS.next s).tape.length+1=s.tape.length := by
  cases h : s.tape with
  | nil => exact False.elim (a h)
  | cons x v =>
    cases x
    · simp [CTS.next,h]
    have e : program.rules s.phase=[] := by
      exact Classical.byContradiction fun q => u ⟨by rw [h];rfl,q⟩
    simp [CTS.next,h,e]

theorem recurring (p : domain n w) (e : w≠intact n) (j : Nat) :
    ∃k≥j,writes (state program w k) := by
  have liveAny (i : Nat) : ¬CTS.halted (state program w i) := by
    rcases p with (rfl|⟨k,l,z,rfl⟩)|⟨k,_,rfl⟩
    · exact False.elim (e rfl)
    · exact Square.live n k z (Nat.le_of_lt l) i
    exact live n k i
  apply Classical.byContradiction
  intro h
  let f := state program w
  have a (k : Nat) : (f (j+k)).tape.length+k=(f j).tape.length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have u := shorter (f (j+k)) (liveAny _) (fun v => h ⟨j+k,by omega,v⟩)
      have p : f (j+(k+1))=CTS.next (f (j+k)) := Focus.Path.successor _ _ _
      rw [p]
      omega
  have := a ((f j).tape.length+1)
  omega

end Rule30.SparseTag.Square.Pivot
