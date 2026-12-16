import Rule30.DoubleRelayReelStationJointRoute

/-! All-tick verification on the edited round, including the windows
that end after its return. -/
namespace Rule30.DoubleRelay.Reel.Station.Joint
open HiddenTile HiddenTile.Holly.Home
open Feed (Stream)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {x y : Row} {c h : Bool} {f : Stream} {i : Nat}

theorem hears (a b : Bool) (g : Prepared x y (c,true) c h) (u : Nat) (l : u≤9752) :
    run (edit a b x) (756+u) sensor=Nine.beat (output a b) u := by
  have z := (launched a b g).free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,←run_add,Fir.view] at z
  simpa only [Nine.beat,true_and] using z

theorem fires (a : Bool) (g : Prepared x y (c,true) c h) :
    lamp.fires (run (edit a a x) 756) := by
  have d := launched a a g
  rw [show output a a=0 by simp [output]] at d
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [Fir.view,show (18:Int)+(-784+j)= -766+j by omega]
  change Fir.view (run (edit a a x) 756) (-766) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i z
    rw [d.2.1 _ z,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := d.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem before (x : Row) (a b : Bool) (t : Nat) (l : t<779) :
    run (edit a b x) t sensor=run x (154+t) sensor := by
  rw [run_add]
  apply light_cone
  intro j _ u
  apply Decidable.byContradiction
  intro e
  have w := (only a b (run x 154) j).mp e
  unfold sensor at u
  omega

theorem heard (a b : Bool) (g : Live x f i (c,true) c) (t : Nat) (lt : t<12074) :
    watch (edit a b x) t ↔ t=756 ∧ a=b := by
  constructor
  · intro w
    have l : 756≤t+486 := by
      apply Decidable.byContradiction
      intro z
      let v := 504-t
      obtain ⟨u,d⟩ := Nine.high v
      rw [←w _ (by unfold v;omega),show t+(v+u.val)=504+u.val by unfold v;omega,
        before _ _ _ _ (by omega),show 154+(504+u.val)=658+u.val by omega,g.ready.blank] at d
      contradiction
    have r : t+587≤756+9752 := by
      apply Decidable.byContradiction
      intro z
      let v := 12074+658-t
      obtain ⟨u,d⟩ := Nine.high v
      rw [←w _ (by unfold v;omega),show t+(v+u.val)=12074+(658+u.val) by unfold v;omega,
        run_add,←returned,(written a b g).ready.blank] at d
      contradiction
    let u := t+486-756
    have m := w 486 (by decide)
    have n := w 587 (by decide)
    rw [show Nine.beat 0 486=false by decide,show t+486=756+u by unfold u;omega,
      hears a b g.ready _ (by unfold u;omega)] at m
    rw [show Nine.beat 0 587=true by decide,show t+587=756+(u+101) by unfold u;omega,
      hears a b g.ready _ (by unfold u;omega)] at n
    obtain ⟨z,e⟩ := MovingReel.watch.drop m n
    have v : output a b=0 ↔ a=b := by cases a <;> cases b <;> decide
    exact ⟨by unfold u at e;omega,v.mp z⟩
  rintro ⟨rfl,rfl⟩
  exact lamp.confirmed (fires a g.ready)

theorem detected (a b : Bool) (g : Live x f i (c,true) c) (t : Nat) (lt : t<12074) :
    lamp.fires (run (edit a b x) t) ↔ t=756 ∧ a=b := by
  refine ⟨fun m => (heard a b g t lt).mp (lamp.confirmed m),?_⟩
  rintro ⟨rfl,rfl⟩
  exact fires a g.ready

theorem delivered (a b : Bool) (g : Live x f i (c,true) c) (t : Nat) (lt : t<12074) :
    watch (edit a b x) t ↔ t=756 ∧ Siren.get (run (edit a b x) 12051)=Siren.flag := by
  rw [heard a b g t lt,xnor a b g.ready]

end Rule30.DoubleRelay.Reel.Station.Joint
