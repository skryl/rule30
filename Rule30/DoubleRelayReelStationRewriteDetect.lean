import Rule30.DoubleRelayReelStationRewriteLoop

/-! Both detectors, tested continuously from the tape row, identify
exactly the actual appends. This includes all legal tape replacements. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open HiddenTile HiddenTile.Holly.Home
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def appends (c : CTS.Config program) := c.tape.head?=some true
def event (s : Form) (t : Nat) :=
  ∃j,t=period*j+756 ∧ appends (iterateSource CTS.next s.config j)

variable {x y z : Row} {s d : Form} {t : Nat}

theorem hears (g : Slot s z) (u : Nat) (l : u≤9752) :
    run z (756+u) sensor=Nine.beat (phase s.pair) u := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  have v := (launched s b (Live.ready r)).free.hears
    (j:=-85) (t:=u) (by unfold Nine.rail;omega) (by decide)
  rw [Fir.view_run,←run_add,Fir.view] at v
  simpa only [Nine.beat,true_and] using v

theorem emits (g : Slot s z) (w : phase s.pair=0) :
    lamp.fires (run z 756) := by
  obtain ⟨v,e⟩ : ∃v,Nine.Launched (Fir.view (run z 756) (-766)) 1027 0 v := by
    obtain ⟨p,x,i,b,r,rfl⟩ := g
    rw [←w]
    exact ⟨_,launched s b (Live.ready r)⟩
  rw [lamp.atView,Nine.fires]
  intro j l u
  rw [Fir.view,show (18:Int)+(-784+j)= -766+j by omega]
  change Fir.view (run z 756) (-766) j=Nine.signal j
  rw [Nine.signal]
  split
  · rename_i q
    rw [e.2.1 _ q,Nine.arm,if_neg (by unfold Nine.rail;omega)]
  have r := e.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

private theorem early (g : Slot s z) (u : Fin 10) :
    run z (504+u.val) sensor=false := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  rw [show (false:Bool)=run x (154+(504+u.val)) sensor by
    rw [show 154+(504+u.val)=658+u.val by omega,(Live.ready r).blank],run_add x 154]
  apply light_cone
  intro j _ l
  exact outside _ _ _ (by unfold sensor at l;omega)

private theorem late (g : Slot s z) (u : Fin 10) :
    run z (12074+(658+u.val)) sensor=false := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  rw [run_add]
  exact (Live.ready (returned s b r)).blank u

private theorem necessary (g : Slot s z) (w : watch z t) (lt : t<period) :
    t=756 ∧ phase s.pair=0 := by
  unfold period at lt
  have l : 756≤t+486 := by
    apply Decidable.byContradiction
    intro k
    let v := 504-t
    obtain ⟨u,q⟩ := Nine.high v
    rw [←w _ (by unfold v;omega),show t+(v+u.val)=504+u.val by unfold v;omega,early g] at q
    contradiction
  have r : t+587≤756+9752 := by
    apply Decidable.byContradiction
    intro k
    let v := 12074+658-t
    obtain ⟨u,q⟩ := Nine.high v
    rw [←w _ (by unfold v;omega),show t+(v+u.val)=12074+(658+u.val) by unfold v;omega,late g] at q
    contradiction
  let u := t+486-756
  have m := w 486 (by decide)
  have n := w 587 (by decide)
  rw [show Nine.beat 0 486=false by decide,show t+486=756+u by unfold u;omega,
    hears g _ (by unfold u;omega)] at m
  rw [show Nine.beat 0 587=true by decide,show t+587=756+(u+101) by unfold u;omega,
    hears g _ (by unfold u;omega)] at n
  obtain ⟨q,e⟩ := MovingReel.watch.drop m n
  exact ⟨by unfold u at e;omega,q⟩

theorem active (s : Form) : phase s.pair=0 ↔ appends s.config := by
  unfold appends
  cases s <;> decide

theorem sound (g : Slot s z) (t : Nat) : watch z t → event s t := by
  intro w
  let k := t/period
  let u := t%period
  have e : t=period*k+u := by unfold u k period;omega
  rw [e,Wire.resume] at w
  obtain ⟨a,b⟩ := necessary (closed g k) w (by unfold u period;omega)
  exact ⟨k,by omega,by rw [source];exact (active _).mp b⟩

theorem complete (g : Slot s z) (t : Nat) : event s t → lamp.fires (run z t) := by
  rintro ⟨k,rfl,e⟩
  rw [source] at e
  rw [run_add]
  exact emits (closed g k) ((active _).mpr e)

theorem detector (g : Slot s z) (t : Nat) :
    (watch z t ↔ event s t) ∧ (lamp.fires (run z t) ↔ event s t) :=
  ⟨⟨sound g t,fun e => lamp.confirmed (complete g t e)⟩,
    ⟨fun e => sound g t (lamp.confirmed e),complete g t⟩⟩

theorem rawDetector (g : Slot s z) (t : Nat) :
    watch z t ↔ ∃k,t=period*k+756 ∧ run z (period*k) (-69)=true := by
  rw [(detector g t).1,event]
  exact exists_congr (fun k => and_congr_right (fun _ => (physical g k).symm))

/-- The detector marks each write. These cycles continue indefinitely. -/
def simulation : Simulation CTS.next appends lamp where
  Rel q z := ∃s : Form,q=s.config ∧ Slot s z
  finish := by
    rintro _ z ⟨s,rfl,g⟩ w
    exact ⟨756,emits g ((active _).mpr w)⟩
  advance := by
    rintro _ z ⟨s,rfl,g⟩ w
    refine ⟨period,by decide,⟨s.next,next s,successor g⟩,?_⟩
    intro j h l
    exact w ((active _).mp (necessary g (lamp.confirmed l) h).2)

theorem correct (g : Slot s z) :
    Halts CTS.next appends s.config ↔ lamp.eventually z := simulation.correct ⟨s,rfl,g⟩

end Rule30.DoubleRelay.Reel.Station.Rewrite
