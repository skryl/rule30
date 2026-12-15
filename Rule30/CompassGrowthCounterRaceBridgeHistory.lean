import Rule30.CompassGrowthCounterRaceBridgeAdvance

/-!
The read head starts at the inlet with both pebbles. The
same uninterrupted observer visits every paired debit, every
moving debit, and finally the next growing transfer with the
actual amount Y−X.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge

def boot (p : Int) := mark .start (home p)

structure Visit (p : Int) (z : Row) (x q t : Nat) (c : State) (f : Place) : Prop where
  source : ∃ k,iterateSource single (down x (x+q) 0) k=c
  station : watch (boot p) z t=mark c.pc f
  current : At c f (run z t)

variable {p : Int} {z : Row} {x q r t k i : Nat}
  {c c' : State} {f f' : Place}

private theorem last_step (c : State) (k : Nat) :
    iterateSource single c (k+1)=single (iterateSource single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (single c)

theorem Visit.step (v : Visit p z x q t c f) (l : c.pc≠.stop) (e : single c=c')
    (g : Follows c.pc f (run z t) c'.pc f' k) : Visit p z x q (t+k) c' f' := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,b⟩ := v.source
    exact ⟨u+1,by rw [last_step,b,e]⟩
  · rw [plus,v.station,g.actual]
  obtain ⟨u,b,a,h,_⟩ := v.current.advance (fun w => l ((live _).mp w))
  rw [e] at a h
  obtain ⟨act,d,s⟩ := a
  obtain ⟨other,j,b⟩ := g
  rw [d] at j
  cases j
  rw [run_add,←b,s]
  exact h

theorem visits (a : Valid p x q r z) (l : i≤x) :
    Visit p z x q (turn i) (down x (x+q) i) (home p) := by
  induction i with
  | zero => exact ⟨⟨0,rfl⟩,rfl,enter a⟩
  | succ i ih =>
    have g := (ih (by omega)).step (fun e => by cases e) (nextX (by omega : i<x) _)
      (paired_step a (by omega))
    have w := g.step (fun e => by cases e) (nextY _ (by omega : i<x+q)) (next_pair a (by omega))
    rwa [show turn i+1+857=turn (i+1) by unfold turn;omega] at w

theorem lastX (a : Valid p x q r z) :
    Visit p z x q (launch x) (spend q 0) (tracked p 0) := by
  have g := visits a (Nat.le_refl _)
  have w := g.step (fun e => by cases e) (emptyX _ _) (first_debit a)
  rwa [Nat.add_sub_cancel_left] at w

theorem spending (a : Valid p x q r z) (l : i≤q) :
    Visit p z x q (visit x i+1) (spend q i) (tracked p i) := by
  induction i with
  | zero => exact lastX a
  | succ i ih =>
    have n : (spend q i).pc≠.stop := by dsimp [spend];split <;> simp
    have v := (ih (by omega)).step n (takeUnit (by omega : i<q)) (take a (by omega))
    have w := v.step (fun e => by cases e) (paid _ _) (put a (by omega))
    rwa [show visit x i+1+1+285=visit x (i+1)+1 by unfold visit;omega] at w

theorem halting (a : Valid p x 0 r z) :
    Visit p z x 0 (launch x+1) stop (home p) :=
  (lastX a).step (fun e => by cases e) tie (empty a)

theorem continuing (a : Valid p x q r z) (l : 0<q) :
    Visit p z x q (visit x q+1+1) (back false q 0) (reading false (goal true p q) q 0) := by
  have n : (spend q q).pc≠.stop := by dsimp [spend];split <;> simp
  exact (spending a (Nat.le_refl _)).step n (enough l) (emptyAfter a l)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
