import Rule30.CompassGrowthCounterRaceChasePark

import Rule30.WatchHeadCanalSluiceCode

/-!
A receiver shared by a whole range of two-counter inputs. There is
one fixed detector on [-64,0]. The long protected pulse from Sluice
needs only a linear budget here, with complementary tests supplying
the space for all earlier ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open ForwardLoom
open ForwardLoom.Scale (detector)
open ForwardLoom.Weave (score)
open Queue.Tower.Sentry.Canal
open Quick.Seven.Library.Steer.Back (repair restore)

def tick (n : Nat) := 22*n
def horizon (m : Nat) := 22*m+6
def guards (m : Nat) := (horizon m+18)/35
def tape (m : Nat) := ForwardLoom.Escort.guard (guards m) [some true]
def point (m : Nat) := ForwardLoom.Scale.pin (tape m)
def residual (m : Nat) := ForwardLoom.Scale.stop (tape m) (guards m)+1224
def report (m : Nat) := horizon m+residual m
def travel (m n : Nat) := horizon m-tick n
def port (m n : Nat) := point m+↑(travel m n)
def idle (m n : Nat) := repair Queue.Flare.Back.blank (travel m n) (point m-1)
  (Balance.board Queue.Flare.Back.blank (tape m) (guards m))
def Fresh (m n : Nat) (x : Row) := ∀ i<port m n,x i=idle m n i

variable {m n : Nat} {x : Row}

theorem lengths (a : n≤m) : tick n+travel m n=horizon m ∧ 6≤travel m n := by
  unfold travel tick horizon
  omega

theorem score_eq (m : Nat) (b : Bool) : score (tape m) b=guards m+b.toNat := by
  rw [tape,(ForwardLoom.Escort.balance ..).1]
  cases b <;> rfl

theorem geometry (m : Nat) :
    point m=25897+49464*↑(guards m) ∧ residual m=82472+164529*guards m := by
  have f (g : Nat) : ForwardLoom.Scale.flips (ForwardLoom.Escort.guard g [some true])=0 := by
    induction g with
    | zero => rfl
    | succ g ih => exact ih
  obtain ⟨a,b,_⟩ := ForwardLoom.Scale.layout (tape m) (guards m)
  rw [tape,(ForwardLoom.Escort.balance _ true _).2,f,
    show ForwardLoom.Weave.trials [some true]=1 from rfl] at a b
  unfold point residual tape
  omega

theorem far (m : Nat) : 1402*↑(horizon m)<ForwardLoom.Scale.start (tape m) := by
  have a := (geometry m).1
  unfold point ForwardLoom.Scale.pin guards at a
  omega

theorem deadline (a : n≤m) (y : Nat) (l : y≤2*n+1) : 22*y+2<report m := by
  have b := (geometry m).2
  unfold guards horizon at b
  unfold report horizon
  omega

theorem restored (m n : Nat) :
    run (idle m n) (travel m n)=Balance.board Queue.Flare.Back.blank (tape m) (guards m) ∧
    ∀u≤travel m n,∀i>point m-1-↑(travel m n)+↑u,
      run (idle m n) u i=run Queue.Flare.Back.blank u i := by
  have b (t : Nat) : run Queue.Flare.Back.blank t=Queue.Flare.Back.blank := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  apply restore
  intro i hi
  rw [b]
  exact Balance.above _ _ _ (by unfold point at hi;omega)

theorem clear (m n : Nat) : Sluice.Clear (idle m n) (port m n) (travel m n) := by
  intro i hi _
  unfold port at hi
  exact (restored m n).2 0 (by omega) i (by omega)

theorem release {x : Row} (h : Balance.Setup x (tape m) (guards m)) (u : Nat) :
    detector.fires (run x u) ↔ u=residual m ∧ x (point m)=true := by
  have z := h.late rfl (by rw [score_eq];omega) u
  rw [←point,score_eq] at z
  rw [z,residual]
  cases x (point m) <;> simp

theorem silent {t u : Nat} (h : Balance.Setup (run x t) (tape m) (guards m))
    (a : t≤horizon m) (e : u≤t) : ¬detector.fires (run x u) := by
  apply ForwardLoom.Escort.clear h.1.1 _ _ e
  · have := far m
    omega
  rw [ForwardLoom.Scale.geometry,ForwardLoom.Scale.stop]
  omega

theorem transit {v : Nat → Row} (h : Fresh m n (v 0))
    (q : Sluice.Front v (port m n) (travel m n)) :
    let d := travel m n
    (∀u≤d,¬detector.fires (v u)) ∧
    (∀i<point m,v d i=Balance.board Queue.Flare.Back.blank (tape m) (guards m) i) ∧
    v d (point m)=v 0 (port m n) := by
  have z : port m n-↑(travel m n)=point m := Int.add_sub_cancel _ _
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have l : ↑(travel m n)<port m n := by have := (geometry m).1;omega
    rw [q.shadow h l u hu]
    apply silent (m:=m) (t:=travel m n) _ (by unfold travel;omega) hu
    rw [(restored m n).1]
    exact Balance.ready ..
  · intro i hi
    rw [q.west h _ (by omega) i (by omega),(restored m n).1]
  rw [←z]
  exact q.transmit h (clear m n)

theorem robust {v : Nat → Row} (h : Fresh m n (v 0))
    (q : Sluice.Front v (port m n) (travel m n)) :
    let d := travel m n
    (∀u≤d,¬detector.fires (v u)) ∧
    ∀u,detector.fires (run (v d) u) ↔ u=residual m ∧ v 0 (port m n)=true := by
  have g := transit h q
  refine ⟨g.1,?_⟩
  intro u
  rw [release (Balance.keepBelow (Balance.ready ..) g.2.1),g.2.2]

theorem stage (a : n≤m) (h : Fresh m n (run x (tick n))) :
    (∀i<point m,run x (horizon m) i=Balance.board Queue.Flare.Back.blank
      (tape m) (guards m) i) ∧ run x (horizon m) (point m)=run x (tick n) (port m n) := by
  have g := (transit (v:=run (run x (tick n))) h (Sluice.ordinary _ _ _)).2
  rwa [←run_add,(lengths a).1] at g

theorem trace (a : n≤m) (h : Fresh m n (run x (tick n))) (u : Nat) :
    detector.fires (run x u) ↔ u=report m ∧ run x (tick n) (port m n)=true := by
  have g := stage a h
  have z := Balance.keepBelow (Balance.ready ..) g.1
  by_cases l : u≤horizon m
  · exact iff_of_false (silent z (by omega) l) (by unfold report residual;omega)
  have b := release z (u-horizon m)
  rw [←run_add,Nat.add_sub_of_le (by omega),g.2] at b
  rw [b,report]
  exact and_congr_left fun _ => by omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
