import Rule30.WatchHeadCanalCableSignal

/-! A cold receiver and a replaceable transmitter. The same
message can cross any sufficiently long cable. -/
namespace Rule30.Cable
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable (m : Nat) {x : Row} {u : Nat}

theorem visible (a : u≤(Sluice.station m).ticks) (h : Fresh (Sluice.station m) x u)
    (t : Nat) : detector.fires (run x t) ↔
      u+t=Sluice.report m ∧ x (site (Sluice.station m) u)≠Carrier.ray cold u 1 := by
  have g := detects m (y:=run x) a h (Sluice.ordinary _ _ _)
  have b : 0<Sluice.residual m := by unfold Sluice.residual;omega
  by_cases l : t≤(Sluice.station m).ticks-u
  · exact iff_of_false (g.1 t l) (by unfold Sluice.report;omega)
  let d := (Sluice.station m).ticks-u
  have r := g.2 (t-d)
  rw [←run_add,show (Sluice.station m).ticks-u+(t-d)=t by unfold d;omega] at r
  rw [r,Sluice.report]
  exact and_congr_left fun _ => by unfold d;omega

theorem triggered (a : u≤(Sluice.station m).ticks) (h : Fresh (Sluice.station m) x u) :
    detector.eventually x ↔ x (site (Sluice.station m) u)≠Carrier.ray cold u 1 := by
  constructor
  · rintro ⟨t,f⟩
    exact ((visible m a h t).mp f).2
  intro b
  refine ⟨Sluice.report m-u,(visible m a h _).mpr ⟨?_,b⟩⟩
  unfold Sluice.report
  omega

private theorem empty (s : ForwardLoom.Balance.Station) :
    Fresh s (idle s) 0 ∧ idle s (site s 0)=Carrier.ray cold 0 1 := by
  constructor
  · intro i _
    rw [run]
  have z := lineAfter s 0 (site s 0) (by
    unfold site ForwardLoom.Balance.Station.ray;omega)
  rw [show site s 0-anchor s=1 by unfold site anchor;omega,run,run] at z
  rw [Carrier.ray,run,Int.natCast_zero,Int.sub_zero]
  exact z

theorem silent : ¬detector.eventually (idle (Sluice.station m)) := by
  intro h
  exact ((triggered m (Nat.zero_le _) (empty _).1).mp h) (empty _).2

theorem isolated (h : joins x u) (g : 30*u≤(Sluice.station m).ticks)
    (p : 0<u) (t : Nat) (e : t<(Sluice.station m).ticks) :
    ¬detector.fires (run (join (Sluice.station m) x) t) := by
  intro z
  apply silent m
  refine ⟨t,?_⟩
  intro j
  have a : j.val<65 := by simpa [detector] using j.isLt
  have b : detector.start+↑j.val≤(Sluice.station m).point := by
    have f := Sluice.positive m
    change (-64:Int)+↑j.val≤_
    omega
  rw [←untouched _ h g p t e _ b]
  exact z j

theorem history (h : joins x u) (g : 30*u≤(Sluice.station m).ticks)
    (p : 0<u) (b : 4∣u) (t : Nat) :
    detector.fires (run (join (Sluice.station m) x) t) ↔
      t=Sluice.report m ∧ run x u (port u)=true := by
  have a := fresh _ h g
  by_cases l : t<u
  · exact iff_of_false (isolated m h g p t (by omega)) (by unfold Sluice.report;omega)
  have r := visible m (by omega : u≤_) a (t-u)
  rw [←run_add,Nat.add_sub_of_le (by omega : u≤t),property _ g,normal b,quiet] at r
  rw [r]
  exact and_congr_right fun _ => by simp

end Rule30.Cable
