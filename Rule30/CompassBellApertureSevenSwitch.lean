import Rule30.CompassBellApertureSevenWindows

/-!
All but the last opportunity on the single-defect run really are
vetoes. A single change at the same distance can also be made after
an arbitrary number of completed vetoes on the untouched orbit.
-/
namespace Rule30.Watched.Control.Seven.Edge

theorem Onward.carry {x : Nat} (u : Onward x) (n : Nat) :
    ∃ z,Onward z ∧ Gap (row (train n x)) (70*n) (row z) := by
  induction n generalizing x with
  | zero => exact ⟨x,u,Gap.refl _⟩
  | succ n ih =>
    obtain ⟨z,v,g⟩ := u.next
    obtain ⟨y,p,e⟩ := ih v
    rw [Nat.mul_succ,Nat.add_comm (70*n) 70,←train_step]
    exact ⟨y,p,(transport n g).trans e⟩

theorem lastTen {x : Nat} (h : Match x (capture (dot 5) 1459) 1459) (n : Nat) :
    Attempts (run (row (train (n+1) x)) (1421+70*n)) 10 := by
  obtain ⟨z,u,e⟩ := journey_ok (k:=203) h single
  obtain ⟨y,p,g⟩ := u.carry n
  have a : Gap (row (train (n+1) x)) (1421+70*n) (row (extend y)) :=
    (transport (n+1) e).trans (wallStep g)
  rw [a.eq]
  exact p.last

theorem priorSet {n j : Nat} (h : j<203+10*n) :
    let y := run (dot (n+1+5)) (7*j+6)
    y 1=false ∧ y 2=true := by
  have a := trigger n
  have g (i : Nat) (b : i<1421+70*n) : Live i (run (dot (n+5)) i) := by
    induction i with
    | zero =>
      refine ⟨?_,a.2 _ b⟩
      intro k l;rw [run,dot,flip,if_neg (by omega)]
    | succ i ih => exact ⟨restores (ih (by omega)),a.2 _ b⟩
  have p := g (7*j+6) (by omega)
  have d : dot (n+1+5)=FeedRail.shift 15 (dot (n+5)) := by
    rw [shiftDot (n+1),shiftDot n,Nat.mul_succ,FeedRail.shifts]
  dsimp only
  rw [d,FeedRail.moved,FeedRail.shift,FeedRail.shift,p.stable _ (by decide),
    p.stable _ (by decide),wall,wall,show (7*j+6)%7=6 by omega]
  exact ⟨rfl,rfl⟩

theorem allRequests (n : Nat) : Attempts (dot (n+5)) (203+10*n) := by
  cases n with
  | zero => exact firstSet
  | succ n =>
    intro j l
    by_cases b : j<203+10*n
    · rw [decide_eq_true (by omega : j+1<203+10*(n+1))]
      exact priorSet b
    let m := 1459+70*(n+1)
    have e (i : Int) (v : i≤m) :
        dot (n+1+5) i=row (train (n+1) (capture (dot 5) m)) i := by
      rw [shiftDot,shiftTrain,FeedRail.shift,FeedRail.shift,capturedDot m _ (by omega)]
    let k := j-(203+10*n)
    have q := lastTen (initialDot (m:=m) (by unfold m;omega)) n k (by unfold k;omega)
    rw [cone e _ 1 (by unfold m;omega),cone e _ 2 (by unfold m;omega),
      show 7*j+6=(1421+70*n)+(7*k+6) by unfold k;omega,run_add,
      show decide (j+1<203+10*(n+1))=decide (k+1<10) by
        apply Bool.eq_iff_iff.mpr;simp;unfold k;omega]
    exact q

theorem atReturn (j n : Nat) :
    let y := run (wall 0) (7*j)
    (¬alarm.eventually y) ∧
    First (flip y (15*n+77)) (1421+70*n) ∧
    Attempts (flip y (15*n+77)) (203+10*n) := by
  have a : wall (7*j)=wall 0 := by
    funext i;rw [wall,wall,show 7*j%7=0 by omega]
  dsimp only
  rw [ether,a,show (15*n+77:Int)=15*(↑(n+5:Nat):Int)+2 by omega]
  exact ⟨silent,trigger n,allRequests n⟩

end Rule30.Watched.Control.Seven.Edge
