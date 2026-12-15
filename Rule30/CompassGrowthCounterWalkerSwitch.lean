import Rule30.CompassGrowthCounterWalkerLoop

/-!
A physical intervention occurs at a return to the origin. Every
outbound reconstruction on the edited path stays on the same
side of the edit. Neither position nor direction gets reset.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker

variable {k : Nat} (p : Program k) (c : State k) (n : Nat) (b : Bool)
  {s : Nat → Crop}

theorem after_edit (a : Interrupt s (input p c) n b) (i j : Nat) :
    let t := tickAt (input p c) n
    jump (past (s (t+i+j)) j)=jump (align (s (t+i))) := by
  let w := input p c
  let v := visit w n
  let u := state (Stored.start w) n
  let t := tickAt w n
  have g : Live p (source p c n) u := by
    unfold u w
    rw [started]
    exact ((installed p c).trajectory n).1
  have r : Top u.data := by
    unfold u w
    rw [started,((installed p c).trajectory n).2.1]
    exact (upper p c).after _
  have x : v.data=Ruler.frame (code.row w) t := (loop p c n).1
  have h : Stream (after s t) (replace (run (code.row w) t) (port v+↑t) b) := a.2
  rw [edit_site x b] at h
  obtain ⟨z,d⟩ := complete g r b
  change jump (past (s (t+i+j)) j)=_
  rw [Nat.add_assoc]
  exact readback h.shifted d z i j

theorem edited (a : Interrupt s (input p c) n b) : Clear s := by
  let w := input p c
  let t := tickAt w n
  intro i h j l
  by_cases e : i<t
  · have q : remaining s 1 t=0 := (before p c n b a).1
    have z : i+1+jump (align (s i))≤t := by
      by_cases f : i+1+jump (align (s i))≤t
      · exact f
      exact False.elim ((next_at h).2 t e (by omega) q)
    have y : i+j<t := by omega
    let u := fun r => if r<t then s r else sample (Stored.start w) r
    have f : Stream u (code.row w) := by
      intro r
      dsimp only [u]
      split
      · rename_i m;exact a.1 _ m
      exact loaded p c r
    have d : Top (code.row w) := by unfold w;rw [prepare];exact upper p c
    have r := readback f.motion d (Cursor.seed p c) i j
    simpa only [u,if_pos e,if_pos y] using r
  have d : t+(i-t)=i := by omega
  have f := after_edit p c n b a (i-t) j
  change jump (past (s (t+(i-t)+j)) j)=jump (align (s (t+(i-t)))) at f
  rwa [d] at f

theorem before_edit (a : Interrupt s (input p c) n b) :
    let t := tickAt (input p c) n
    track s t=.back 0 ∧ ∀ i<t,
      fire (s i) (track s i)=true ↔ ∃ m, i=tickAt (input p c) m ∧ Two.stopped p (source p c m) := by
  have f := edited p c n b a
  simp only [returns f,coincide f]
  exact before p c n b a

theorem switch (a : Interrupt s (input p c) n b) (m : Nat) :
    let w := input p c
    let v := write (visit w n) b
    let t := tickAt w n+m
    let d := source p c n
    fire (s t) (track s t)=true ↔
      (m=0 ∧ Two.stopped p d ∧ b=true) ∨
      ∃ j, m=date (jump v) (move v) j ∧
        Two.stopped p (source p (update p d b) j) := by
  dsimp only
  rw [coincide (edited p c n b a)]
  exact Clock.switch p c n b a m

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker
