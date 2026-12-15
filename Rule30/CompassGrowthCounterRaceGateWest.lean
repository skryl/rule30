import Rule30.CompassGrowthCounterRaceGateEast

/-!
The return transfers the credited quotient. The changed
wave shrinks with the same timing as the reference. Backward
induction then pairs a complete accepting trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (Board Room)
open Rebound (digit scan)

variable {b : Board} {m i k : Nat} {z : Row}

theorem Pass.begin (r : Room b 0 m) (p : Pass b m) (a : Shadow m 25 z) :
    Paired b (b.date 0 m+25) (Grid.beginY m) 0 z := by
  have t := r.active
  have g := p 1 (by decide) r.active _
    (a.carry (k:=268) rfl (by unfold scan Rebound.limit;omega))
  rw [Grid.checkFirst,show b.date 0 m+293=b.date 0 m+25+268 by omega] at g
  refine Paired.step (fun u => by cases u) (Grid.openY r.active) (Grid.startY r)
    ?_ (a.safe (by unfold Rebound.limit;have := r.active;omega)) g
  simp [Grid.beginY,Grid.issue,r.start,a.first r.active]

theorem Home.prior (l : i<Grid.quote 0 m) (p : Home b m (i+1)) : Home b m i := by
  intro z a
  have h : Grid.backTime m (i+1)≤Rebound.limit m := by
    unfold Grid.quote at l;unfold Grid.backTime Rebound.limit;omega
  have g := p _ (a.carry (k:=858) (by unfold Grid.backTime;omega) h)
  have q := a.after (k:=1) (by unfold Grid.backTime at h ⊢;omega)
  rw [Grid.westNext] at g
  refine Paired.step (fun u => by cases u) (Grid.paid l) (Grid.toward _ l) rfl
    (a.safe q.time) ?_
  refine Paired.step (fun u => by cases u) (Grid.filled ..) (Grid.pay ..) rfl
    (q.safe (by unfold Grid.backTime at h ⊢;omega)) ?_
  rw [←run_add]
  exact g

theorem Home.last (t : Grid.Turn b 0 m k) (p : Pass b (Grid.quote 0 m)) :
    Home b m (Grid.quote 0 m) := by
  intro z a
  have e : m%3=0 := congrArg Fin.val t.zero
  have h : Grid.backTime m (Grid.quote 0 m)+1=Rebound.next m+25 := by
    unfold Grid.backTime Grid.quote Rebound.next;omega
  have g := a.carry h (by unfold Rebound.next Rebound.limit;omega)
  have v := g.shrink
  rw [show m/3=Grid.quote 0 m by unfold Grid.quote;omega] at v
  refine Paired.step (fun u => by cases u) (Grid.again ..) (Grid.arrive ..) rfl
    (a.safe (by rw [h];exact g.time)) ?_
  rw [t.next]
  exact p.begin t.later.room v

theorem Home.first (p : Home b m (Grid.quote 0 m)) : Home b m 0 := by
  have q (i n : Nat) (e : i+n=Grid.quote 0 m) : Home b m i := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at e;rwa [e]
    | succ n ih => exact (ih (i+1) (by omega)).prior (by omega)
  exact q 0 _ (Nat.zero_add _)

theorem accepting (s : b.u≤b.h) (a : Grid.Ready b 0 m k) : Pass b m := by
  induction k generalizing m with
  | zero =>
    cases a with
    | hot h e _ => exact (Debit.end h e).all h
    | cold _ _ g => omega
  | succ k ih =>
    cases a with
    | pass h e t =>
      exact (Debit.turn h e (Home.last ⟨h,e,t⟩ (ih t)).first).all h

theorem Window.paired {r : Nat} {c : Board} (a : Window b m r)
    (d : Grid.Ready c 0 r k) (s : c.u≤c.h) :
    Paired c (Grid.check c 0 r r) (Grid.debit 0 r r) (Grid.spot 0 r)
      (replacement b m r) :=
  accepting s d r a.positive (Nat.le_refl _) _ a.wave

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
