import Rule30.TagRelayApexResetLane
import Rule30.TagRelayApexBeaconPrefix
import Rule30.TagRelayApexReturn

/-! An active-high stationary phase-five sample controls the message
that returns to the original register. Forcing it high on any label
produces the phase-five response, with the western continuation intact. -/
namespace Rule30.TagRelay.Apex.Reset
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Rotor.Front.Pair.Compass (stock bit)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Ruler (frame)
open Fir (view)

variable {x y : Row} {i : Nibble} {r : Receiver} {n k w v : Nat} {j : Int}

def write (x : Row) : Row := fun j => if j=sensor then true else run x 2115 j

theorem value (g : Ready x (route r n y) i) (l : 148≤n) :
    run x 2115 sensor=decide (i=5) := by
  rw [Beacon.hears g l (by omega),Fixed.tone]
  by_cases p : i=5
  · rw [if_pos ⟨p,rfl⟩,decide_eq_true p]
  rw [if_neg (by simp [p]),decide_eq_false p]
  decide +kernel

theorem single (g : Ready x (route r n y) i) (l : 148≤n) (j : Int) :
    write x j≠run x 2115 j ↔ j=sensor ∧ i≠5 := by
  by_cases e : j=sensor
  · subst j
    simp [write,value g l]
  simp [write,e]

theorem unchanged (g : Ready x (route r n y) 5) (l : 148≤n) :
    write x=run x 2115 := by
  funext j
  exact Decidable.byContradiction (fun h => ((single g l j).mp h).2 rfl)

theorem coordinates (x : Row) : raised (start x)=view (write x) 808 := by
  funext j
  rw [raised,frame,start,Fir.view_run,←run_add,view,view,write]
  rw [show 662+1453=2115 by decide,show (-645:Int)+(j+↑(1453:Nat))=808+j by omega]
  simp only [show 808+j=sensor ↔ j= -1692 by unfold sensor;omega]

def port (x : Row) (n w : Nat) :=
  view (frame (raised x) (flight n)) (plan.rail n-↑w)

theorem kept (h : Transit.Sent plan x n i) (p : i≠5) (l : j<↑w) :
    port x n w j=plan.port x n w j := by
  have e : 1453+flight n=plan.date n := by
    change 1453+(47+10*n)=1500+10*n
    omega
  rw [port,Transit.Plan.port,view,view,west h p (Nat.le_refl _) (by omega),e]

theorem zero (h : Transit.Sent plan x n i) (p : i≠5) (w : Nat) :
    Transit.Contact (port x n w) w 0 := by
  refine ⟨fun t l => False.elim (by omega),?_⟩
  intro j l
  rw [show 9*0=0 by decide,Ruler.origin,port,view,
    show plan.rail n-↑w+(↑w+↑j)=plan.rail n+↑j by omega,
    contact h p (by omega) (by omega)]
  simp only [show plan.rail n+↑j=plan.rail n ↔ j=0 by omega]
  split
  · rfl
  rw [stock]
  apply bit.same
  change (95+(-1736-9*(n:Int)+↑j)+11*↑(1543+(47+10*n):Nat))%101=_
  omega

private theorem altered (g : Ready x (route r n y) i) (l : 148≤n) (p : i≠5)
    (a : r.Align) (c : r.Calm 243) (z : r.Works 0 w v) :
    LeftEq (view (run (write x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) y ∧
    Has (view (run (write x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) 0 w v := by
  have s := (routed g l).sent
  have f := (launch (y:=r.arm plan Apex.west n y) g).1
  have d : plan.rail n≤0 := by change -1736-9*(n:Int)≤0;omega
  have e := (Receiver.prepared s f d a).2
  have u : r.Set (port (start x) n r.width) 0 := by
    refine ⟨zero s p _,?_⟩
    intro j b
    rw [kept s p (by omega)]
    exact e _ b
  have h := u.receive c (by decide) a.1 z (y:=y) (by
    intro j b
    rw [kept s p (by omega),Receiver.install s f d _ (by have := a.1;omega),
      Receiver.panel,if_pos b])
  have e' : frame (port (start x) n r.width) r.ticks =
      view (run (write x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks) := by
    funext j
    rw [port,coordinates,Home.Nine.frameView,←Ruler.add,frame,Fir.view_run,view,view]
    congr 1
    change 808+(-1736-9*(n:Int)-↑r.width+j+↑(47+10*n+r.ticks:Nat))=_
    omega
  rwa [e'] at h

/-- The receiver itself can be replaced. All that is needed after
the pulse is its certificate for delay zero. -/
theorem received (g : Ready x (route r n y) i) (l : 148≤n)
    (a : r.Align) (c : r.Calm 243) (z : r.Works 0 w v) :
    LeftEq (view (run (write x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) y ∧
    Has (view (run (write x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) 0 w v := by
  by_cases p : i=5
  · subst i
    rw [unchanged g l,←run_add,show 2115+(flight n+r.ticks)=2162+10*n+r.ticks by
      unfold flight;omega]
    exact Apex.received g l a c z
  exact altered g l p a c z

theorem message_at (g : Ready x (route reader n y) i) (l : 148≤n) :
    LeftEq (view (run (write x) (1407+10*n)) (↑n-1182)) y ∧
    Has (view (run (write x) (1407+10*n)) (↑n-1182)) 0 38 (message 5) := by
  have h := received g l readerAligned quiet (recognized 5)
  have a : reader.width=1661 := rfl
  have b : reader.ticks=1360 := rfl
  rwa [a,b,show flight n+1360=1407+10*n by unfold flight;omega,
    show (n:Int)-881-↑(1661:Nat)+↑(1360:Nat)=↑n-1182 by omega] at h

def remaining (k : Nat) := 14577+86*k

theorem time (k : Nat) : 2115+remaining k=period k := by
  unfold remaining period;omega

theorem returned (f : Finish) (g : Ready x (f.issue k y) i) :
    Ready (run (write x) (remaining k)) y (phase (f.state 5) k) := by
  have a := message_at (y:=f.west (carry k y)) g (far k)
  have b := f.land a.1 a.2
  have c := Home.Sixteen.Ready.after (k:=k) (y:=y) b
  have e : Home.Sixteen.orbit (view
      (run (view (run (write x) (1407+10*distance k)) (↑(distance k)-1182)) 260)
        (-109)) k=run (write x) (remaining k) := by
    funext j
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,
      view,view,view]
    congr 1 <;> simp only [distance,remaining] <;> omega
  rwa [e] at c

end Rule30.TagRelay.Apex.Reset
