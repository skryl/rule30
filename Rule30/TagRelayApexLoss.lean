import Rule30.TagRelayApexLossLane
import Rule30.TagRelayApexBeaconStream

/-! A cleared bit of a generated 0110 suppresses the stationary
report. The next command, including the full western continuation,
is exactly the command selected by ordinary phase five. -/
namespace Rule30.TagRelay.Apex.Loss
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Ruler (frame)
open Fir (view)
open Fixed (signature baseline tone)
open Rotor.Front.Pair.Compass (stock bit)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {x y : Row} {n k t : Nat} {f : Finish}

def erase (x : Row) : Row := fun j => if j= -876 then false else run x 2066 j
def trial (x : Row) (t : Nat) : Row :=
  if t<2066 then run x t else run (erase x) (t-2066)
def missed (t : Nat) :=
  if 2066≤t ∧ t<2162 then report.testBit (t-2066) else baseline t

theorem coordinates (x : Row) : cut (start x)=view (erase x) 759 := by
  funext j
  rw [cut,frame,start,Fir.view_run,←run_add,view,view,erase]
  rw [show 662+1404=2066 by decide,show (-645:Int)+(j+↑(1404:Nat))=759+j by omega]
  simp only [show 759+j= -876 ↔ j= -1635 by omega]

theorem sample (g : Ready x (route reader n y) 5) (a : 148≤n)
    (l : t≤2161+9*n) : trial x t sensor=missed t := by
  by_cases h : t<2066
  · rw [trial,if_pos h,Beacon.hears g a l,tone,if_neg (by omega),missed,if_neg (by omega)]
  have u := column (routed g a) (t:=t-2066)
    (by change -1736-9*(n:Int)-2≤_;omega)
  rw [coordinates,frame,Fir.view_run,view,
    show (759:Int)+(-1643-↑(t-2066:Nat)+↑(t-2066:Nat))=sensor by unfold sensor;omega] at u
  rw [trial,if_neg h,u,missed]
  by_cases e : t<2162
  · rw [if_pos (by omega),if_pos (by omega)]
  rw [if_neg (by omega),if_neg (by omega),baseline,if_neg (by omega),stock]
  exact bit.same (by omega)

theorem erased (g : Ready x (f.issue k y) 5) :
    run x 2115 sensor=true ∧ trial x 2115 sensor=false := by
  have u := sample (y:=f.west (carry k y)) g (far k) (t:=2115) (by omega)
  rw [u,Beacon.hears (y:=f.west (carry k y)) (r:=reader) g (far k) (by omega)]
  decide +kernel

private theorem silent (t : Nat) : signature baseline t≠true := by
  have e : baseline=tone 0 := by
    funext s
    rw [tone,if_neg (by simp)]
  rw [e,Ne,Fixed.unique]
  simp

theorem absent (t : Nat) : signature missed t≠true := by
  by_cases w : t+6<2066 ∨ 2162≤t
  · have e (s : Nat) (h : s≤6) : missed (t+s)=baseline (t+s) := by
      rw [missed,if_neg (by omega)]
    apply fun a => silent t ?_
    have y : missed t=baseline t := e 0 (by decide)
    rwa [signature,y,e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),e 5 (by decide),e 6 (by decide),←signature] at a
  have q : ∀r : Fin 102,signature missed (2060+r.val)≠true := by decide +kernel
  have v := q ⟨t-2060,by omega⟩
  dsimp only at v
  rwa [show 2060+(t-2060)=t by omega] at v

def port (x : Row) (n w : Nat) := view (frame (cut x) (flight n)) (plan.rail n-↑w)

theorem message_at (g : Ready x (route reader n y) 5) (l : 148≤n) :
    LeftEq (view (run (erase x) (1456+10*n)) (↑n-1182)) y ∧
    Has (view (run (erase x) (1456+10*n)) (↑n-1182)) 0 38 (message 5) := by
  have c := routed g l
  have u := (launch (y:=reader.arm plan west n y) g).1
  have v : plan.rail n≤0 := by change -1736-9*(n:Int)≤0;omega
  have q := Receiver.prepared c.sent u v readerAligned
  have eq (j : Int) (a : j≤↑reader.width+1) :
      port (start x) n reader.width j=plan.port (start x) n reader.width j := by
    rw [port,Transit.Plan.port,view,view,contact c (by omega)]
  have s : reader.Set (port (start x) n reader.width) 0 := by
    refine ⟨⟨fun _ h => False.elim (by omega),?_⟩,?_⟩
    · intro j b
      have h := q.1.2 j (by change j<2;omega)
      rw [show plan.offset 5=0 by rfl,show 9*0=0 by decide,Ruler.origin] at h
      rw [show 9*0=0 by decide,Ruler.origin,eq _ (by omega)]
      exact h
    intro j b
    rw [eq _ (by omega)]
    exact q.2 _ b
  have m := s.receive quiet (by decide) readerAligned.1 (recognized 5) (y:=y) (by
    intro j b
    rw [eq _ (by omega),Receiver.install c.sent u v _ (by have := readerAligned.1;omega),
      Receiver.panel,if_pos b])
  have e : frame (port (start x) n reader.width) reader.ticks=
      view (run (erase x) (1456+10*n)) (↑n-1182) := by
    funext j
    rw [port,coordinates,Home.Nine.frameView,←Ruler.add,frame,Fir.view_run,view,view,
      show reader.ticks=1360 by rfl,show reader.width=1661 by rfl,
      show flight n+1360=1456+10*n by unfold flight;omega]
    congr 1
    change 759+(-1736-9*(n:Int)-↑(1661:Nat)+j+↑(1456+10*n:Nat))=_
    omega
  rwa [e] at m

def remaining (k : Nat) := 14626+86*k

theorem time (k : Nat) : 2066+remaining k=period k := by unfold remaining period;omega

theorem returned (f : Finish) (g : Ready x (f.issue k y) 5) :
    Ready (run (erase x) (remaining k)) y (phase (f.state 5) k) := by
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

end Rule30.TagRelay.Apex.Loss
