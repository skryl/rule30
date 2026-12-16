import Rule30.TagRelayApexLossBlankLane

/-! After clearing the two high cells of a physical flag the station
is quiet. The delay changes from zero to two. The entire continuation
of any aligned receiver is still installed correctly. -/
namespace Rule30.TagRelay.Apex.Loss.Blank
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Fixed (baseline tone)

variable {x y : Row} {i : Nibble} {r : Receiver} {n w v t k : Nat}

def erase (x : Row) : Row := fun j => if j= -875 then false else Loss.erase x j

def trial (x : Row) (t : Nat) : Row :=
  if t<2066 then run x t else run (erase x) (t-2066)

def port (x : Row) (n w : Nat) :=
  view (frame (cut x) (flight n)) (plan.rail n-↑w)

theorem coordinates (x : Row) : cut (start x)=view (erase x) 759 := by
  funext j
  rw [cut,Loss.coordinates,view,view,erase]
  simp only [show 759+j= -875 ↔ j= -1634 by omega]

theorem contact (g : Corridor x n 5) (w : Nat) : Transit.Contact (port x n w) w 2 := by
  constructor
  · intro t l j a b
    rw [port,Home.Nine.frameView,←Ruler.add,early_wire g (by omega) (by omega)
      (by omega),stock]
    apply bit.same
    change (95+(-1736-9*↑n-↑w+j)+11*↑(1494+(96+10*n+t):Nat))%101=_
    omega
  intro j l
  rw [port,Home.Nine.frameView,←Ruler.add,show 9*2=18 by decide,
    last_wire g (by omega) (by omega),stock,
    bit.same (j:=93+11*↑(18:Nat)+j) (by
      change ((95:Int)+(-1736-9*↑n-↑w+(↑w+↑j))+11*↑(1494+(96+10*n+18):Nat))%101=_
      omega)]
  simp only [show plan.rail n-↑w+(↑w+↑j)=plan.rail n+4 ↔ j=2*2 by omega]

theorem receive (g : Ready x (route r n y) 5) (l : 148≤n)
    (a : r.Align) (c : r.Calm 243) (z : r.Works 2 w v) :
    LeftEq (view (run (erase x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) y ∧
    Has (view (run (erase x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) 0 w v := by
  have h := routed g l
  have u := (launch (y:=r.arm plan west n y) g).1
  have d : plan.rail n≤0 := by change -1736-9*(n:Int)≤0;omega
  have q := Receiver.prepared h.sent u d a
  have eq (j : Int) (b : j<↑r.width) :
      port (start x) n r.width j=plan.port (start x) n r.width j := by
    rw [port,Transit.Plan.port,view,view,lower h (Nat.le_refl _) (by omega),
      show 1404+flight n=plan.date n by change 1404+(96+10*n)=1500+10*n;omega]
  have s : r.Set (port (start x) n r.width) 2 := by
    refine ⟨contact h _,?_⟩
    intro j b
    rw [eq _ (by omega)]
    exact q.2 _ b
  have m := s.receive c (by decide) a.1 z (y:=y) (by
    intro j b
    rw [eq _ (by omega),Receiver.install h.sent u d _ (by have := a.1;omega),
      Receiver.panel,if_pos b])
  have e : frame (port (start x) n r.width) r.ticks=
      view (run (erase x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks) := by
    funext j
    rw [port,coordinates,Home.Nine.frameView,←Ruler.add,frame,Fir.view_run,view,view]
    congr 1
    change 759+(-1736-9*(n:Int)-↑r.width+j+↑(96+10*n+r.ticks:Nat))=_
    omega
  rwa [e] at m

theorem observe (g : Ready x (route r n y) 5) (a : 148≤n)
    (l : t≤2161+9*n) : trial x t sensor=baseline t := by
  by_cases h : t<2066
  · rw [trial,if_pos h,Beacon.hears g a l,tone,if_neg (by omega)]
  have u := column (routed g a) (t:=t-2066)
    (by change -1736-9*(n:Int)-2≤_;omega)
  rw [coordinates,frame,Fir.view_run,view,
    show (759:Int)+(-1643-↑(t-2066:Nat)+↑(t-2066:Nat))=sensor by unfold sensor;omega] at u
  rw [trial,if_neg h,u,baseline,if_neg (by omega),stock]
  exact bit.same (by omega)

theorem unchanged (g : Ready x (route r n y) i) (l : 148≤n) (p : i≠5) :
    erase x=run x 2066 := by
  have a := packet g l 2 (by decide)
  rw [if_neg p] at a
  funext j
  rw [erase,Loss.unchanged g l p]
  split
  · subst j;exact a
  rfl

theorem message_at (g : Ready x (route reader n y) 5) (l : 148≤n) :
    LeftEq (view (run (erase x) (1456+10*n)) (↑n-1182)) y ∧
    Has (view (run (erase x) (1456+10*n)) (↑n-1182)) 0 38 (message 6) := by
  have p := receive g l readerAligned quiet (recognized 6)
  rwa [show flight n+reader.ticks=1456+10*n by change 96+10*n+1360=_;omega,
    show (n:Int)-881-↑reader.width+↑reader.ticks=↑n-1182 by
      change (n:Int)-881-↑(1661:Nat)+↑(1360:Nat)=_;omega] at p

theorem returned (f : Finish) (g : Ready x (f.issue k y) 5) :
    Ready (run (erase x) (remaining k)) y (phase (f.state 6) k) := by
  have a := message_at (y:=f.west (carry k y)) g (far k)
  have b := f.land a.1 a.2
  have c := Home.Sixteen.Ready.after (k:=k) (y:=y) b
  have e : Home.Sixteen.orbit (view
      (run (view (run (erase x) (1456+10*distance k)) (↑(distance k)-1182)) 260)
        (-109)) k=run (erase x) (remaining k) := by
    funext j
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,
      view,view,view]
    congr 1 <;> simp only [distance,remaining] <;> omega
  rwa [e] at c

end Rule30.TagRelay.Apex.Loss.Blank
