import Rule30.TrackSpoolSpindleWatchFourRailStock
import Rule30.TrackSpoolSpindleWatchFourThirdSeries

/-!
The extra contact ray can travel an arbitrary distance before
the count operation consumes it. All eight triples produce the same
count record after any even number of 9-tick relays. In the two
equal-input cases the extra site survives literally at every relay.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Delay
open Ruler (frame)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
open Third (Triple Total small mark meter)
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000

def rails (k : Nat) := List.replicate k plate
def track (n : Nat) := rails (2*n)++[meter]
def turn (q : State) (c : Bool) : State :=
  match q with
  | 0 => 0
  | 1 => if c then 1 else 0
  | 2 => 3
  | _ => 2
def bit (q : State) (c : Bool) := c || decide (q≠0)

theorem table : ∀q : State,∀c : Bool,∀u : Fin 4,
    advance (65536*(16384*u.val+Third.record q c)+plate.code) 9%16384=
      Third.record (turn q c) (bit q c) := by
  decide +kernel

theorem facts : (∀q : State,∀c : Bool,
    mark (turn (turn q c) (bit q c)) (bit (turn q c) (bit q c))=mark q c) ∧
    (∀b : Bool,turn (small b) b=small b ∧ bit (small b) b=b) := by
  decide +kernel

theorem length (k : Nat) : StripPlan.width (rails k)=16*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show rails (k+1)=plate::rails k by unfold rails;rw [List.replicate_succ],
      StripPlan.width,ih,show plate.width=16 by rfl]
    omega

variable {x : Row} {j : Int} {q : State} {c : Bool} {ps : List Part}

theorem tick (h : Triple x j q c) (s : StripPlan.Ready x j (plate::ps)) :
    Triple (frame x 9) (j-16) (turn q c) (bit q c) ∧
    StripPlan.Ready (frame x 9) (j-16) ps := by
  obtain ⟨u,v⟩ := Burst.room h (Third.facts.1 q c).1 2
  have a := HiddenTile.Pace.join s.first v plate.bound
  refine ⟨(steps a 9).trim (Nat.le_refl _) (table q c u),s.again ?_⟩
  intro i l
  change i+16<18 at l
  exact h.port.clear i (by omega)

theorem hold (k : Nat) (h : Triple x j (small c) c)
    (s : StripPlan.Ready x j (rails k++ps)) :
    Triple (frame x (9*k)) (j-↑(16*k:Nat)) (small c) c ∧
    StripPlan.Ready (frame x (9*k)) (j-↑(16*k:Nat)) ps := by
  induction k generalizing x j with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.sub_zero]
    exact ⟨h,s⟩
  | succ k ih =>
    rw [show rails (k+1)=plate::rails k by unfold rails;rw [List.replicate_succ],
      List.cons_append] at s
    obtain ⟨g,v⟩ := tick h s
    rw [(facts.2 c).1,(facts.2 c).2] at g
    rw [show 9*(k+1)=9+9*k by omega,Ruler.add,
      show j-↑(16*(k+1):Nat)=j-16-↑(16*k:Nat) by omega]
    exact ih g v

theorem total (n : Nat) (h : Triple x j q c) (s : StripPlan.Ready x j (track n++ps)) :
    Total (frame x (18*n+15)) (j-↑(32*n:Nat)-23) q c ∧
    StripPlan.Ready (frame x (18*n+15)) (j-↑(32*n:Nat)-23) ps := by
  induction n generalizing x j q c with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.sub_zero]
    exact Third.read h s
  | succ n ih =>
    rw [show track (n+1)=plate::plate::track n by
      unfold track rails
      rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,
        List.cons_append,List.cons_append],List.cons_append,List.cons_append] at s
    obtain ⟨t,u⟩ := tick h s
    obtain ⟨v,y⟩ := tick t u
    obtain ⟨a,b⟩ := ih v y
    rw [show 18*(n+1)+15=9+(9+(18*n+15)) by omega,Ruler.add,Ruler.add (frame x 9),
      show j-↑(32*(n+1):Nat)=j-16-16-↑(32*n:Nat) by omega]
    unfold Total at a
    rw [facts.1] at a
    exact ⟨a,b⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Delay
