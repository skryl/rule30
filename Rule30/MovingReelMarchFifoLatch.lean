import Rule30.MovingReelMarchFifoEdit

/-!
A single edit of either emitted bit changes the next tail and
every later tail. The surrounding program is repeated AND or OR.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Program boot skip)
open Cache (At)
open Center.Reverse (word)

def repeated (v : Bool) := program (fun _=>latch v)
def start (v : Bool) := boot (repeated v) (seed v v)

variable {p : Program} {z : Row} {v a b : Bool} {i : Nat}

theorem fixedFrame (v : Bool) (n : Nat) : Frame (repeated v) (slot n) (latch v) :=
  (show Fits (repeated v) (fun _=>latch v) (n+1) from fun _ _=>rfl).frame

theorem fixedPair (v : Bool) (n : Nat) : At (repeated v) (start v) (slot n) 24 (pair v v) := by
  induction n with
  | zero =>
    exact loadPair (At.start (initial v v) _) rfl rfl
  | succ n ih =>
    have h := (update (fixedFrame v n) ih).2.2
    rw [show latch v v v=v by cases v <;> rfl] at h
    rw [show slot (n+1)=slot n+5 by unfold slot;omega]
    exact h

theorem Frame.rebase {m k : Nat} {f : Gate} (h : Frame p m f) (e : i+k=m) :
    Frame (skip p i) k f := by
  subst m
  constructor
  · exact h.head
  · rw [skip,←Nat.add_assoc];exact h.tail
  · rw [skip,←Nat.add_assoc];exact h.k1
  · rw [skip,←Nat.add_assoc];exact h.k2
  rw [skip,←Nat.add_assoc];exact h.k3

theorem persists (h : At p z i 24 (pair a b)) (l : latch v a b=b)
    (r : ∀n,Frame p (i+5*n) (latch v)) (n : Nat) : lane z (i+5*n+2)=b := by
  have steady (n : Nat) : At p z (i+5*(n+1)) 24 (pair b b) := by
    induction n with
    | zero =>
      have e := (update (show Frame p i (latch v) from r 0) h).2.2
      rw [l] at e;exact e
    | succ n ih =>
      have e := (update (r (n+1)) ih).2.2
      rw [show latch v b b=b by cases v <;> cases b <;> rfl] at e
      rw [show i+5*(n+1+1)=i+5*(n+1)+5 by omega]
      exact e
  cases n with
  | zero => exact (update (r 0) h).2.1
  | succ n => exact (update (r (n+1)) (steady n)).2.1

theorem diagnostic (v : Bool) (r n : Nat) :
    let i := slot r
    let z := start v
    lane z (slot (r+1+n)+2)=v ∧
    lane (altered z (i+1)) (4+5*n+2)=(!v) ∧
    lane (altered z (i+2)) (3+5*n+2)=(!v) := by
  dsimp only
  have h := fixedPair v r
  have e := fixedFrame v r
  refine ⟨(update (fixedFrame v (r+1+n)) (fixedPair v (r+1+n))).2.1,?_,?_⟩
  · exact persists (v:=v) (changeHead h e) (by cases v <;> rfl)
      (fun j=>(fixedFrame v (r+1+j)).rebase (by unfold slot;omega)) n
  exact persists (v:=v) (changeTail h e) (by cases v <;> rfl)
    (fun j=>(fixedFrame v (r+1+j)).rebase (by unfold slot;omega)) n

end Rule30.MovingReel.March.Fifo
