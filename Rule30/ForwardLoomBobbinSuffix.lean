import Rule30.ForwardLoomBobbinDrive

/-! Changing the entering write position rotates the child offsets. Mean next length over the five rotations is exactly the current length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Suffix

open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
variable {n m : Nat} {w u v : Tape}

/-- Adding a constant to all one positions. -/
def rotate (p : Digit) (w : Tape) := w.map fun d => p+d

/-- Offsets of the children, relative to the sweep's initial write position. -/
def offsets (w : Tape) := (send 0 w).ones

theorem translate (w : Tape) (p q : Digit) :
    (send (p+q) w).ones=rotate p (send q w).ones := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    have f (p q r : Digit) : next (p+q) r=p+next q r ∧ put (p+q) r=rotate p (put q r) := by
      decide +revert
    rw [send.cons,send.cons,(f p q r).1,(f p q r).2]
    simp only [pre,ih,rotate,List.map_append]

theorem shifted (w : Tape) (p : Digit) : (send p w).ones=rotate p (offsets w) := by
  have h := translate w p 0
  rwa [(show ∀d : Digit,d+0=d by decide) p] at h

theorem extent (w : Tape) (p : Digit) : (send p w).ones.length=(offsets w).length := by
  rw [shifted,rotate,List.length_map]

theorem cons (r : Digit) (w : Tape) :
    (offsets (r::w)).length=(put 0 r).length+(offsets w).length := by
  rw [offsets,send.cons,pre,List.length_append,extent]

/-- Rotate the available offsets by p, then collect the new offsets. -/
def step (p : Digit) (w : Tape) := offsets (rotate p w)

theorem average (w : Tape) :
    (step 0 w).length+(step 1 w).length+(step 2 w).length+
      (step 3 w).length+(step 4 w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    have g (p : Digit) : (step p (r::w)).length=(put 0 (p+r)).length+(step p w).length :=
      cons _ _
    have count (r : Digit) :
        (put 0 (0+r)).length+(put 0 (1+r)).length+(put 0 (2+r)).length+
          (put 0 (3+r)).length+(put 0 (4+r)).length=5 := by decide +revert
    simp only [g,List.length_cons]
    have := count r
    omega

/-- A suffix controlling the next write position and every additional one. -/
def force (q : Digit) (w : Tape) (s : State) :=
  middle (steer (send q w).write s.write s.ones)

theorem forced (q : Digit) (w : Tape) (s : State) :
    turn ⟨q,w++force q w s⟩=pre (send q w).ones s := by
  change send q (w++_)=_
  rw [send.append,force,step2,chosen]

theorem cost (q : Digit) (w : Tape) (s : State) :
    (force q w s).length≤5*s.ones.length+4 := by
  rw [force,middle,List.length_map]
  exact Fifo.cost _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Suffix
