import Rule30.TrackSpoolQuotientLinkRead

/-!
A single installed board produces both arrays and a stationary alarm
for a failed second divide. The starting phases and every date and
spatial address depend only on array length.
-/
namespace Rule30.TrackSpool.Quotient.Link
open LampStop
open LampStop.Octave (Edge Op execute execute_append install steps origin limit)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)

def testHead (i : S) := decide (i≠0)
def tail := judge testHead
def slots (n : Nat) := 8*n+120+244*(4*n)+120
def duration (n : Nat) := 3552*slots n+7003
def start (n : Nat) := origin (duration n) (slots n)
def script (w : Tape) := header w ++ body (strip w) ++ tail
def board (w : Tape) := install 0 (script w)
def mask (f : Bool) (x : Row) (n : Nat) :=
  read f (run x (3552*(8*n+120))) (origin (duration n) (244*(4*n)+120)) (4*n)

theorem tail_size : tail.length=120 := Octave.size _
theorem tail_ok (i : S) : execute tail i=1 ↔ i≠0 := by
  rw [tail,judge,Octave.correct,testHead]
  by_cases h : i=0 <;> simp [h,show (0:S)≠1 by decide]

theorem size (w : Tape) : (script w).length=slots w.length := by
  rw [script,List.length_append,List.length_append,header_size,body_size,strip_size,tail_size]
  rfl

theorem date (w : Tape) : steps (script w)=duration w.length := by rw [steps,size];rfl

theorem outside (w : Tape) :
    Past (board w) (limit (duration w.length) (slots w.length)) ∧
    ∀r,start w.length+305≤r → board w r=false := by
  have g := Octave.outside 0 (script w)
  simp only [date,size] at g
  exact g

theorem physical (w : Tape) (f : Bool) :
    mask f (board w) w.length=axis f (enter w) (strip w) := by
  let v := body (strip w) ++ tail
  have g : header w ++ v=script w := (List.append_assoc _ _ _).symm
  obtain ⟨h,u⟩ := Octave.through 0 (header w) v
  rw [g,date,header_read,header_size] at h
  rw [g,date,header_size] at u
  have l : v.length=244*(4*w.length)+120 := by
    rw [show v=body (strip w) ++ tail by rfl,List.length_append,body_size,strip_size,tail_size]
  rw [l] at h
  rw [l] at u
  unfold v at u
  simp only [Octave.west,Octave.tape_append,List.length_append,body_size,strip_size,tail_size] at u
  have x := all f h (v:=strip w) u
  rw [strip_size] at x
  exact x

theorem alarm (w : Tape) (t : Nat) :
    detector.fires (run (board w) t) ↔
    t=Dock.date (duration w.length) ∧ w.count true%4≠0 := by
  rw [board,Octave.fires,date,script,execute_append,execute_append,
    header_read,body_step,closed,tail_ok]
  have p : ∀q,pack q≠0 ↔ q≠0 := by decide +kernel
  rw [p,Ne,normal]
  rfl

theorem two (w : Tape) :
    let x := board w
    let n := w.length
    let u := mask false x n
    let v := mask true x n
    u.count true=division (w.count true) ∧ v=thin u ∧
    v.count true=division (division (w.count true)) ∧
    ∀t,detector.fires (run x t) ↔ t=Dock.date (duration n) ∧ u.count true%2≠0 := by
  dsimp only
  rw [physical,physical]
  obtain ⟨m,k,l⟩ := pair w
  refine ⟨m,k,l,?_⟩
  intro t
  unfold a at m
  rw [alarm,m,division]
  split <;> omega

end Rule30.TrackSpool.Quotient.Link
