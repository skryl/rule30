import Rule30.RecurrentDelay

/-!
One infinite physical execution. The output of a delayed write is
the stored input of the next one. The sending gate keeps running
while preceding signals are in transit.
-/
namespace Rule30.Recurrent.Far

def iteration (g h : Bool) : Nat → Bool × Bool
  | 0 => (g,h)
  | n+1 =>
    let (a,b) := iteration g h n
    (!a,b ^^ a)

theorem every (g h : Bool) (n : Nat) :
    Running (frame (load g h) (244+4*n)) (pair (iteration g h n).1 (iteration g h n).2) := by
  induction n with
  | zero => exact launch g h
  | succ n ih =>
    rw [show 244+4*(n+1)=244+4*n+4 by omega,frame_add _ (244+4*n) 4]
    exact ih.advance

theorem listed (g h : Bool) (n : Nat) :
    let x := frame (load g h) (244+4*n)
    run x 4 72 = (iteration g h n).1 ∧
    run x 6 423 = (iteration g h n).2 ∧
    run x 1297 (-11) = run x 4 72 ∧
    run x 1297 (-3) = run x 6 423 ∧
    run x 1308 (-10) = !(run x 6 423) ∧
    run x 1310 (-9) = (iteration g h (n+1)).2 ∧
    run x 1310 (-9) = run (frame (load g h) (244+4*(n+1))) 1297 (-3) := by
  let x := frame (load g h) (244+4*n)
  have r := every g h n
  have s : run x 4 72 = (iteration g h n).1 := r.issue.2.1
  have old : run x 6 423 = (iteration g h n).2 := r.issue.2.2
  dsimp only
  refine ⟨s,old,r.delayed.1,r.delayed.2.1.trans old.symm,?_,?_,?_⟩
  · rw [r.delayed.2.2.1,r.issue.2.2]
  · rw [r.delayed.2.2.2,r.issue.2.1]
    rfl
  · rw [show 244+4*(n+1)=244+4*n+4 by omega,frame_add _ (244+4*n) 4]
    exact r.link.1.symm

theorem at_tick (x : Row) (n t : Nat) (i : Int) :
    run (frame x (244+4*n)) t i =
      run x (3172+52*n+t) (i-1464-24*(n:Int)) := by
  unfold frame
  rw [translate,← run_add]
  congr 1 <;> omega

/-- The two independent diagnostic edits can be made at any round.
The ordinary orbit is the case e = f = false. -/
theorem test (g h e f : Bool) (n : Nat) :
    let x := frame (load g h) (244+4*n)
    let p := (iteration g h n).1 ^^ e
    let v := (iteration g h n).2
    emit x e 72 = p ∧
    receipt x e (-11) = p ∧
    receipt x e (-3) = v ∧
    run (receipt x e) 11 (-10) = !v ∧
    run (write (receipt x e) f) 2 (-9) = ((v ^^ f) ^^ p) :=
  ⟨(every g h n).emitted e,(every g h n).controlled e f⟩

end Rule30.Recurrent.Far
