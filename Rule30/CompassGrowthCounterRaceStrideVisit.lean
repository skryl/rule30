import Rule30.CompassGrowthCounterRaceStrideWatch

/-!
A checkpoint includes its predicted elapsed time, age of the
turning frame, position and finite flag. Only the latter two
are stored by the reader. A trail demands the correct source
instruction at each visit and forbids intermediate visits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
open Stop (detector)

structure Check where
  t : Nat
  a : Nat
  u : Int
  fresh : Bool

def Check.go (p : Check) (f : Bool) (d : Lane) (k : Nat) : Check :=
  ⟨p.t+k,age p.a d k,travel p.u d k,f⟩

def display (z : Row) (c : March.State) (p : Check) : View :=
  ⟨mark c.pc p.fresh p.u,frame (run z p.t) p.a⟩

def order (z : Row) (c : March.State) (p : Check) :=
  issue c.pc p.fresh p.u (frame (run z p.t) p.a)

inductive Trail (x y : Nat) : March.State → Nat → Prop
  | start : Trail x y (March.start x y) 25
  | step {c : March.State} {t k : Nat} (v : Trail x y c t)
      (l : 0<k) (b : k≤831)
      (e : (watch (boot (March.physical x y)) (t+k)).reader.wait.val=0)
      (pc : (watch (boot (March.physical x y)) (t+k)).reader.pc=(March.single c).pc)
      (s : ∀n,0<n → n<k →
        (watch (boot (March.physical x y)) (t+n)).reader.wait.val≠0) :
      Trail x y (March.single c) (t+k)

structure Visit (x y : Nat) (c : March.State) (p : Check) : Prop where
  trail : Trail x y c p.t
  current : watch (boot (March.physical x y)) p.t=display (March.physical x y) c p
  safe : x<y ∨ p.t≤March.testY y+1

variable {x y t k : Nat} {c c' : March.State} {p p' : Check}

private theorem last_step (c : March.State) (k : Nat) :
    iterateSource March.single c (k+1)=March.single (iterateSource March.single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (March.single c)

theorem Trail.source (v : Trail x y c t) :
    ∃ k,iterateSource March.single (March.start x y) k=c := by
  induction v with
  | start => exact ⟨0,rfl⟩
  | step _ _ _ _ _ _ ih =>
    obtain ⟨k,g⟩ := ih
    exact ⟨k+1,by rw [last_step,g]⟩

theorem Visit.silent (v : Visit x y c p) (h : t<p.t) :
    ¬ detector.fires (run (March.physical x y) t) := by
  rcases v.safe with g|g
  · exact fun a => March.never g ⟨t,a⟩
  exact March.silent (by omega)

theorem Visit.next (v : Visit x y c p) (e : March.single c=c')
    (d : Lane) (k : Nat) (o : order (March.physical x y) c p=⟨c'.pc,p'.fresh,d,k⟩)
    (h : p.go p'.fresh d k=p') (b : x<y ∨ p'.t≤March.testY y+1) :
    Visit x y c' p' := by
  have g := bounded c.pc p.fresh p.u (frame (run (March.physical x y) p.t) p.a)
  unfold order at o
  rw [o] at g
  have r := progress o
  have j : p.t+k=p'.t := congrArg Check.t h
  have l : travel p.u d k=p'.u := congrArg Check.u h
  have m : age p.a d k=p'.a := congrArg Check.a h
  have current : watch (boot (March.physical x y)) p'.t=display (March.physical x y) c' p' := by
    rw [←j,plus,v.current,display,r.1]
    dsimp only
    rw [l,m,←run_add,j]
    rfl
  refine ⟨?_,current,b⟩
  · rw [←e,←j]
    refine .step v.trail g.1 g.2 (by rw [j,current];rfl) (by rw [e,j,current];rfl) ?_
    intro n a w
    rw [plus,v.current]
    exact r.2 n a w

def waiting (t : Nat) : Check := ⟨t,0,-2,false⟩

theorem begins (x y : Nat) : Visit x y (March.start x y) (waiting 25) :=
  ⟨.start,launch _,.inr (by dsimp [waiting,March.testY];omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
