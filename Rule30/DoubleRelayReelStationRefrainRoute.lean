import Rule30.DoubleRelayReelStationRefrainPin

/-! Every intervention induces a valid independent flight, receiver
and restored register. There is no change to the command stream. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile HiddenTile.Holly.Home
open CyclicScan.Twin (after combine)
open Feed (Stream restore)
open Siren (Quad flag controls tail)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def Pin.returned (p : Pin) (x : Row) := run (p.edit x) 12162
def Pin.change (p : Pin) (x : Row) (e : Nat) := trial x (p.edit (run x e)) (e+66)

variable {x y : Row} {b h : Bool} {i : Nat} {f : Stream}

theorem launched (p : Pin) (g : Prepared x y (true,b) true h) :
    Nine.Launched (Fir.view (run (p.edit x) 844) (-766)) 1027 (phase (p.effect b))
      (Holly.batch Nine.land (landing h y)) := by
  have a := Nine.climbed (i:=phase (p.effect b)) (y:=Nine.arm 1027 (Holly.batch Nine.land (landing h y)))
    (reroute p g)
  have e : Fir.view (run (Fir.view (run (p.edit x) 204) (-126)) 640) (-640)=
      Fir.view (run (p.edit x) 844) (-766) := by
    funext j
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  exact ⟨by decide,e ▸ a⟩

theorem landed (p : Pin) (g : Prepared x y (true,b) true h) :
    Holly.Held (Fir.view (run (p.edit x) 12139) 14) (landing h y) (arrives (p.effect b)) := by
  let z := Fir.view (run (p.edit x) 844) (-766)
  have a := (launched p g).receive
  have v := Nine.landed (x:=Nine.port z 1027) (y:=landing h y) (i:=phase (p.effect b)) ⟨a.1,a.2⟩
  have e : Recurrent.frame (Nine.port z 1027) 5=Fir.view (run (p.edit x) 12139) 14 := by
    funext j
    rw [Recurrent.frame,Nine.port.actual,Fir.view_run,←run_add]
    unfold z
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  rw [e] at v
  exact v

theorem arrival (p : Pin) (g : Prepared x y (true,b) true h) :
    Siren.get (run (p.edit x) 12139)=Siren.arrived (p.effect b) :=
  Siren.payload (landed p g)

theorem written (p : Pin) (g : Live x f i (true,b) true) :
    Live (p.returned x) f (i+1) (Nand.update (p.effect b)) (f i) := by
  have a : Holly.Held (after (p.edit x) 12139 14) (landing (f i) (tape f (i+1)))
      (arrives (p.effect b)) := landed p g.ready
  obtain ⟨l,d⟩ := lowered (p:=p.effect b) (y:=(restore (f i)).load (tape f (i+1))) a
  have v := finished l d
  rw [combine,combine,show after (p.edit x) (12139+(8+15)) (14+(-3+ -11))=p.returned x by
    funext j;rw [CyclicScan.Twin.after,ForwardLoom.Braid.view,
      show (14:Int)+(-3+ -11)+j=j by omega];rfl] at v
  exact ⟨v.1,v.2⟩

theorem hears (p : Pin) (g : Live x f i (true,b) true) (u : Nat) (l : u≤9752) :
    run (p.edit x) (844+u) sensor=Nine.beat (phase (p.effect b)) u := by
  have z := (launched p g.ready).free.hears (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,←run_add,Fir.view] at z
  simpa only [Nine.beat,true_and] using z

theorem fires (p : Pin) (g : Live x f i (true,b) true) (e : phase (p.effect b)=0) :
    lamp.fires (run (p.edit x) 844) := by
  have a := launched p g.ready
  rw [e] at a
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [Fir.view,show (18:Int)+(-784+j)= -766+j by omega]
  change Fir.view (run (p.edit x) 844) (-766) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i z
    rw [a.2.1 _ z,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := a.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem before (p : Pin) (x : Row) (t : Nat) (l : t<824) :
    run (p.edit x) t sensor=run x (66+t) sensor := by
  rw [run_add]
  apply light_cone
  intro j _ u
  have z : -27≤p.site := by cases p <;> decide
  exact if_neg (by unfold sensor at u;omega)

theorem beforeReturn (p : Pin) (g : Live x f i (true,b) true) (t : Nat) (lt : t<12162) :
    watch (p.edit x) t ↔ t=844 ∧ phase (p.effect b)=0 := by
  constructor
  · intro w
    have a : 844≤t+486 := by
      apply Decidable.byContradiction
      intro z
      let v := 592-t
      obtain ⟨u,d⟩ := Nine.high v
      rw [←w _ (by unfold v;omega),show t+(v+u.val)=592+u.val by unfold v;omega,
        before _ _ _ (by omega),show 66+(592+u.val)=658+u.val by omega,g.ready.blank] at d
      contradiction
    have l : t+587≤844+9752 := by
      apply Decidable.byContradiction
      intro z
      let v := 12162+658-t
      obtain ⟨u,d⟩ := Nine.high v
      rw [←w _ (by unfold v;omega),show t+(v+u.val)=12162+(658+u.val) by unfold v;omega,
        run_add,←Pin.returned,(written p g).ready.blank] at d
      contradiction
    let u := t+486-844
    have r := w 486 (by decide)
    have q := w 587 (by decide)
    rw [show Nine.beat 0 486=false by decide,show t+486=844+u by unfold u;omega,
      hears p g _ (by unfold u;omega)] at r
    rw [show Nine.beat 0 587=true by decide,show t+587=844+(u+101) by unfold u;omega,
      hears p g _ (by unfold u;omega)] at q
    obtain ⟨z,e⟩ := MovingReel.watch.drop r q
    exact ⟨by unfold u at e;omega,z⟩
  rintro ⟨rfl,e⟩
  exact lamp.confirmed (fires p g e)

end Rule30.DoubleRelay.Reel.Station.Refrain
