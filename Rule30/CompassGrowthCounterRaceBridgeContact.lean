import Rule30.CompassGrowthCounterRaceBridgeSplit

/-!
The west inverse itself supplies the X-zero read. At the
previous tick the blank launch strip forces the nearest four
western cells low. Earlier X reads still see the periodic 1.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Queue.Tower.Sentry.Canal
open ForwardLoom
open Scale (detector)

def release (m x : Nat) := launch x+flight m
def report (m x : Nat) := release m x+Relay.residual (budget m)

variable {m x y i : Nat} {j : Int} {z : Row}

theorem blank (h : x≤y) (l : port m-4≤j) (u : j<port m) :
    run (physical m x y) (launch x) j=false := by
  rw [fresh h j u]
  have e : 6≤Relay.travel (budget m) (depth m) := by
    change 6≤flight m
    rw [duration];omega
  exact Relay.clear _ _ j (by change port m-_≤_;omega) u

private theorem prior (a : z j=false) (b : z (j+1)=false) (e : step z j=false) :
    z (j-1)=false := by simpa [step,a,b,localRule] using e

theorem zero (h : x≤y) :
    run (physical m x y) (turn x) (port m-4)=false := by
  have r : ray m x+↑(turn x)=port m-1 := by unfold ray launch;omega
  have a := wave (p:=port m) (x:=x) (i:=0) (y:=y) (by omega)
  simp [visit,site] at a
  let z := run (physical m x y) (turn x)
  have zeros (d : Int) (q : 1≤d) (l : d≤3) : step z (port m-d)=false :=
    blank h (by omega) (by omega)
  have w : z (port m)=false := by unfold z;rw [above (by omega),a.2.1]
  have a₁ : z (port m-1)=false := by unfold z;rw [above (by omega),a.1]
  have stepBack (d : Int) (q : 1≤d) (l : d≤3)
      (u : z (port m-d)=false) (v : z (port m-(d-1))=false) :
      z (port m-(d+1))=false := by
    rw [show port m-(d+1)=port m-d-1 by omega]
    exact prior u (by rw [show port m-d+1=port m-(d-1) by omega,v]) (zeros d q l)
  have a₂ : z (port m-2)=false := stepBack 1 (by decide) (by decide) a₁ (by simpa using w)
  have a₃ : z (port m-3)=false := stepBack 2 (by decide) (by decide) a₂ a₁
  exact stepBack 3 (by decide) (by decide) a₃ a₂

theorem debit (h : x≤y) (l : i≤x) :
    run (physical m x y) (turn i) (port m-4)=decide (i≠x) := by
  by_cases e : i=x
  · subst i;rw [zero h,decide_eq_false (by simp)]
  rw [above (by unfold ray launch turn;omega),
    west h (by unfold turn;omega) (by omega),normal,
    Queue.Flare.same (j:=99) (by unfold turn;omega),decide_eq_true e]
  decide

theorem flight_exact {v : Nat → Row} (h : x≤y) (a : v 0=run (physical m x y) (launch x))
    (q : Sluice.Front v (port m) (flight m)) :
    (∀u≤flight m,¬detector.fires (v u)) ∧
    ∀u,detector.fires (run (v (flight m)) u) ↔ u=Relay.residual (budget m) ∧ x=y := by
  have g := Relay.robust (m:=budget m) (n:=depth m) (v:=v) (by rw [a];exact fresh h) q
  dsimp only at g
  rw [a,←port,contact h,decide_eq_true_eq] at g
  exact g

theorem stage (h : x≤y) :
    (∀j<Relay.point (budget m),run (physical m x y) (release m x) j=
      Balance.board Queue.Flare.Back.blank (Relay.tape (budget m)) (Relay.guards (budget m)) j)
    ∧ run (physical m x y) (release m x) (Relay.point (budget m))=decide (x=y) := by
  have g := (Relay.transit (v:=run (run (physical m x y) (launch x)))
    (fresh h) (Sluice.ordinary _ _ _)).2
  rw [←run_add,run,←port,contact h] at g
  exact g

theorem far (l : x≤m) :
    1402*↑(release m x)<Scale.start (Relay.tape (budget m)) := by
  have a := (Relay.geometry (budget m)).1
  unfold Relay.point Scale.pin Relay.guards Relay.horizon budget at a
  rw [release,duration,launch,turn,budget]
  omega

theorem exact (l : x≤m) (h : x≤y) (t : Nat) :
    detector.fires (run (physical m x y) t) ↔ t=report m x ∧ x=y := by
  have g := stage (m:=m) h
  have z := Balance.keepBelow (Balance.ready ..) g.1
  by_cases q : t≤release m x
  · refine iff_of_false ?_ (by unfold report Relay.residual;omega)
    apply Escort.clear z.1.1 (far l) _ q
    rw [Scale.geometry,Scale.stop];omega
  have b := Relay.release z (t-release m x)
  rw [←run_add,Nat.add_sub_of_le (by omega),g.2,decide_eq_true_eq] at b
  rw [b,report]
  exact and_congr_left fun _ => by omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
