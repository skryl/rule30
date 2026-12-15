import Rule30.CompassGrowthCounterRaceGateCut

/-!
Pair the changed row with an actual Grid execution from
some later checkpoint. Each pair uses identical local
orders and has its own positive-duration simulation proof.
This pairs every observer tick, including the waiting ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (Board Follows Watch)
open Stop (detector)

inductive Paired (b : Board) : Nat → Grid.State → Int → Row → Prop where
  | stop {t x j z} (signal : detector.eventually z) :
      Paired b t (Grid.stop x) j z
  | act {t c j z k j'} (live : c.pc≠.stop)
      (here : Follows c.pc j z (Grid.single c).pc j' k)
      (there : Follows c.pc j (b.atTick t) (Grid.single c).pc j' k)
      (safe : ∀u<k,¬detector.fires (run z u))
      (future : Paired b (t+k) (Grid.single c) j' (run z k)) :
      Paired b t c j z

variable {b : Board} {t k : Nat} {c c' : Grid.State} {j j' : Int} {z w : Row}
variable {pc pc' : Grid.Pc}

theorem copy (g : Follows pc j z pc' j' k) (h : Grid.issue pc j z=Grid.issue pc j w) :
    Follows pc j w pc' j' k := by
  obtain ⟨d,a,e⟩ := g
  exact ⟨d,h.symm.trans a,e⟩

theorem Paired.step (l : c.pc≠.stop) (e : Grid.single c=c')
    (g : Follows c.pc j (b.atTick t) c'.pc j' k)
    (r : Grid.issue c.pc j (b.atTick t)=Grid.issue c.pc j z)
    (d : ∀u<k,¬detector.fires (run z u)) (a : Paired b (t+k) c' j' (run z k)) :
    Paired b t c j z := by
  subst c'
  exact .act l (copy g r) g d a

def simulation : Two.Realizes Grid.program detector where
  Rel c z := Grid.simulation.Rel c z ∨ ∃b t j,Paired b t c j z
  finish := by
    rintro c z (h|⟨_,_,_,a⟩) p
    · exact Grid.simulation.finish h p
    cases a with
    | stop g => exact g
    | act l => exact False.elim (l ((Grid.live _).mp p))
  advance := by
    rintro c z (h|⟨b,t,j,a⟩) l
    · obtain ⟨n,p,g,r⟩ := Grid.simulation.advance h l
      exact ⟨n,p,.inl g,r⟩
    cases a with
    | stop => exact False.elim (l rfl)
    | act _ g _ s a => exact ⟨_,g.bounds.1,.inr ⟨_,_,_,a⟩,s⟩

private theorem agreed (g : Follows pc j z pc' j' k) (h : Follows pc j w pc' j' k) :
    Grid.issue pc j z=Grid.issue pc j w := by
  obtain ⟨d,a,p⟩ := g
  obtain ⟨r,u,v⟩ := h
  rw [a,u,show d=r by omega]

private theorem inside (g : Follows pc j z pc' j' k) (h : Follows pc j w pc' j' k)
    (n : Nat) (l : n≤k) :
    Grid.watch (Grid.mark pc j) z n=Grid.watch (Grid.mark pc j) w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Grid.plus,Grid.plus (Grid.mark pc j) w,←ih (by omega)]
    by_cases e : n=0
    · subst n
      change Grid.act j (Grid.issue pc j z)=Grid.act j (Grid.issue pc j w)
      rw [agreed g h]
    have r := g.actual.2 n (by omega) l
    simp only [Grid.watch,Grid.tick,if_neg r]

private theorem still (j : Int) (z : Row) (n : Nat) :
    Grid.watch (Grid.mark .stop j) z n=Grid.mark .stop j := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have g : Grid.tick (Grid.mark .stop j) z=Grid.mark .stop j := by
      change Grid.pending .stop (j+0) 0 0=_
      rw [Int.add_zero];rfl
    rw [Grid.watch,g,ih]

theorem Paired.same (p : Paired b t c j z) (n : Nat) :
    Grid.watch (Grid.mark c.pc j) z n=Grid.watch (Grid.mark c.pc j) (b.atTick t) n := by
  induction p generalizing n with
  | stop => simp only [Grid.stop,still]
  | @act t c j z k j' _ g h _ _ ih =>
    by_cases e : n≤k
    · exact inside g h n e
    rw [show n=k+(n-k) by omega,Grid.plus,Grid.plus (Grid.mark c.pc j) (b.atTick t),
        g.actual.1,h.actual.1,Board.later]
    exact ih _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
