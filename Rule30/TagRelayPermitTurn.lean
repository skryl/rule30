import Rule30.TagRelayPermitPath

/-! At tick 62231, site 3379 is independent of this turn's appendant.
The same two receiver variants support both permit values. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)

def outlet (a : Value) (y : Row) := batch (receiver (short a)) (Holly.load (follow a) y)
def gate (a : Value) (y : Row) := batch sender (outlet a y)
def stage (a : Value) (y : Row) := load lead (gate a y)
def last (a : Value) (y : Row) := batch land (stage a y)
def circuit (a : Value) (y : Row) := Launch (arm 5752 (last a y))
def Round (x : Row) (i a : Value) (y : Row) := Packet x (circuit a y) i
def mouth (x : Row) := view (run x 62231) 3372

variable {x y z : Row} {i j a : Value} {v : Bool}

theorem Round.signal (h : Round x i a y) :
    Launched (start x) 5752 (label i) (last a y) := by
  obtain ⟨f,g⟩ := launch (y:=arm 5752 (last a y)) h
  exact ⟨by decide,f,g⟩

theorem Round.arrival (h : Round x i a y) :
    Packet (view (run x 59241) 4752) (stage a y) (arrive (label i)) := by
  have r : Packet (frame (port (start x) 5752) 7) (stage a y) (arrive (label i)) :=
    landed (y:=stage a y) ⟨h.signal.receive.1,h.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext k
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at r

theorem Round.sent (h : Round x i a y) :
    Held (view (run x 62101) 3432) (gate a y) (enter i) := by
  have r := Held.step (a:=lead) (y:=gate a y) h.arrival
  rw [leadCost,enter_eq] at r
  have e : frame (view (run x 59241) 4752) 220=view (run x 62101) 3432 := by
    funext k;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at r

theorem Round.contact (h : Round x i a y) :
    Contact (mouth x) (Holly.load (follow a) y) (short a) i (head i) := by
  have r := emit (i:=i) (s:=short a) (y:=load (follow a) y) h.sent
  have e : frame (view (run x 62101) 3432) 10=mouth x := by
    funext k;rw [frame,mouth,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at r

theorem Round.pin (h : Round x i a y) : run x 62231 3379=head i :=
  h.contact.pin

theorem discharge (h : Contact (view x 3372) (Holly.load (follow a) y) (short a) i v) :
    Packet (run x 7306) y (write a i v) := by
  have r := Held.step (a:=follow a) (y:=y) h.read
  rw [followCost,leave_eq,←frame_add] at r
  have e : frame (view x 3372) (10+552)=run x 7306 := by
    funext k;rw [frame,Fir.view_run,view]
    congr 1 <;> omega
  rwa [e] at r

theorem Round.returns (h : Round x i a y) :
    Packet (run x period) y (next a i) := by
  rw [show period=62231+7306 by decide,run_add]
  exact discharge h.contact

theorem Round.force (h : Round x i a y) (b : Bool) :
    Packet (run (Hub.replace (run x 62231) 3379 b) 7306) y (write a i b) := by
  have r := h.contact.load b
  have e : Hub.replace (mouth x) 7 b=view (Hub.replace (run x 62231) 3379 b) 3372 := by
    funext k;rw [Hub.replace,mouth,view,view,Hub.replace]
    simp only [show (3372:Int)+k=3379 ↔ k=7 by omega]
  rw [e] at r
  exact discharge r

/-- All program changes are west of a common cut. The receiver
opcode is physically present even when the permit is forced off. -/
theorem Round.command (h : Round x i a y) :
    Packet.Has (run x 62231) 3353 19 (if short a then 388820 else 29403) := by
  have r := receiveSafe (short a)
  rw [receiver,List.all_cons,Bool.and_eq_true] at r
  have p := (Routing.Op.readied (shielded r.1)
    (y:=batch turns (Holly.load (follow a) y)) h.contact.base).1
  have z : Packet.Has (mouth x) (-19) 19 (if short a then 388820 else 29403) := p
  intro k l
  have e := z k l
  rwa [mouth,view,show (3372:Int)+(-19+↑k)=3353+↑k by omega] at e

theorem Contact.same {t : Nat}
    (h : Contact (view x 3372) (Holly.load (follow a) y) (short a) i v)
    {b : Bool} (g : Contact (view z 3372) (Holly.load (follow a) y) (short a) j b)
    (l : t≤7306) : run x t sensor=run z t sensor := by
  by_cases u : t≤130
  · have w := sameWest h.base g.base (t:=t) (j:= -4222) (by omega)
    rwa [Fir.view_run,Fir.view_run,view,view] at w
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 130≤t by omega)
  have r := behind (follow a) (y:=y) h.read g.read (t:=d) (j:= -4162)
    (by rw [followCost];omega) (by rw [followCost];decide)
  have e : run (view x 3372) (13*10+d) (-4222)=run (view z 3372) (13*10+d) (-4222) := by
    rw [resume,resume (view z 3372)]
    exact r
  rwa [Fir.view_run,Fir.view_run,view,view] at e

theorem Round.equal {t : Nat} (h : Round x i a y) (g : Round z j a y)
    (l : t≤69537) (r : t≠1291) : run x t sensor=run z t sensor := by
  by_cases u : t<325
  · exact sameWest h.base g.base (by unfold sensor;omega)
  by_cases f : t<965
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 13*25≤t by omega)
    rw [resume,resume z]
    let b := cold (arm 5752 (last a y))
    exact sameWest (Home.sent (y:=b) h).base (Home.sent (y:=b) g).base (by unfold sensor;omega)
  by_cases p : t≤59241
  · have w := h.signal.same g.signal (t:=t-965) (by omega) (by omega)
    rwa [start,start,Fir.view_run,Fir.view_run,←run_add,←run_add,
      show 965+(t-965)=t by omega,view,view] at w
  by_cases q : t≤62101
  · have w := behind lead (y:=gate a y) h.arrival g.arrival (t:=t-59241) (j:= -5602)
      (by rw [leadCost];omega) (by rw [leadCost];decide)
    rwa [Fir.view_run,Fir.view_run,←run_add,←run_add,show 59241+(t-59241)=t by omega,view,view] at w
  by_cases m : t≤62231
  · have w := sameWest h.sent.base g.sent.base (t:=t-62101) (j:= -4282) (by omega)
    rwa [Fir.view_run,Fir.view_run,←run_add,←run_add,show 62101+(t-62101)=t by omega,view,view] at w
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 62231≤t by omega)
  rw [run_add,run_add z]
  exact Contact.same h.contact g.contact (by omega)

end Rule30.TagRelay.Permit
