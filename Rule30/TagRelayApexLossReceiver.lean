import Rule30.TagRelayApexLoss
import Rule30.TagRelayApexSirenPacket

/-! The lost-packet experiment does not rely on the standard receiver.
Any aligned command that handles delay zero gets its original message
and western continuation. -/
namespace Rule30.TagRelay.Apex.Loss
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Fixed (baseline tone)

variable {x y : Row} {i : Nibble} {r : Receiver} {n w v t : Nat}

theorem receive (g : Ready x (route r n y) 5) (l : 148≤n)
    (a : r.Align) (c : r.Calm 243) (z : r.Works 0 w v) :
    LeftEq (view (run (erase x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) y ∧
    Has (view (run (erase x) (flight n+r.ticks)) (↑n-881-↑r.width+↑r.ticks)) 0 w v := by
  have h := routed g l
  have u := (launch (y:=r.arm plan west n y) g).1
  have d : plan.rail n≤0 := by change -1736-9*(n:Int)≤0;omega
  have q := Receiver.prepared h.sent u d a
  have eq (j : Int) (b : j≤↑r.width+1) :
      port (start x) n r.width j=plan.port (start x) n r.width j := by
    rw [port,Transit.Plan.port,view,view,contact h (by omega)]
  have s : r.Set (port (start x) n r.width) 0 := by
    refine ⟨⟨fun _ ht => False.elim (by omega),?_⟩,?_⟩
    · intro j b
      have e := q.1.2 j (by change j<2;omega)
      rw [show plan.offset 5=0 by rfl,show 9*0=0 by decide,Ruler.origin] at e
      rw [show 9*0=0 by decide,Ruler.origin,eq _ (by omega)]
      exact e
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

theorem packet (g : Ready x (route r n y) i) (l : 148≤n) :
    Has (run x 2066) (-877) 4 (if i=5 then 6 else 0) := by
  have a := routed g l
  let z : Row := fun j => if j<0 then west j else start x j
  have h : Trigger z i := by
    refine ⟨fun j q => if_pos q,?_⟩
    intro j q
    rw [←samePulse,←a.2.2 _ q]
    simp [z,show ¬(j:Int)<0 by omega]
  have e : ∀j,plan.rail n-2≤j → start x j=z j := by
    intro j b
    unfold z
    split
    · exact a.2.1 _ b ‹_›
    rfl
  intro j b
  have p := Ruler.same e 1404 (-1636+↑j)
    (by change -1636 + (j:Int) ≥ -1736-9*(n:Int)-2;omega)
  have c := Siren.observed h j b
  rw [←p,frame,start,Fir.view_run,←run_add,view,
    show (-645:Int)+(-1636+↑j+↑(1404:Nat))= -877+↑j by omega] at c
  exact c.symm

theorem unchanged (g : Ready x (route r n y) i) (l : 148≤n) (p : i≠5) :
    erase x=run x 2066 := by
  have h := packet g l 1 (by decide)
  rw [if_neg p] at h
  funext j
  rw [erase]
  split
  · subst j
    exact h
  rfl

end Rule30.TagRelay.Apex.Loss
