import Rule30.TagRelayApexTagShortChecks

/-! Account for every reading after the stock prefix, including the initial receiver contact and all 388 ticks between receipt and the following command. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

open ForwardLoom.Braid.Bell110Dock.Cert (probeAt)

variable {x y : Row} {i : Nibble} {k t : Nat}

def With (x : Row) (i : Nibble) (k : Nat) :=
  Ready x ((step k).issue spins (Stream.tape program (k+1))) i

theorem setup (g : With x i k) :
    reader.Set (view (run x 15632) (-1195)) (delay i) := by
  have p : Ready x (route reader 1347 ((step k).west
      (carry 8 (Stream.tape program (k+1))))) i := g
  have h := Receiver.prepared (routed p (by decide)).sent (launch p).1
    (by decide) readerAligned
  have e : plan.port (start x) 1347 reader.width=view (run x 15632) (-1195) := by
    funext j
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,view]
    congr 1
    change (-645:Int)+(-13859-↑(1661:Nat)+j+↑(14970:Nat))=_
    omega
  rwa [e] at h

theorem packet (g : With x i k) :
    Has (run x 16992) (-1272) 1437 (payload (decide (k%3=2))) := by
  have p : Ready x (route reader 1347 ((step k).west
      (carry 8 (Stream.tape program (k+1))))) i := g
  have e := (message_at p (by decide)).1
  intro j l
  have w := Tag.west k j l
  rw [←e _ (by omega),view] at w
  simp only [payload,decide_eq_true_eq]
  rw [w]
  congr 1
  omega

theorem boundary (g : With x i k) (r : Nat) (l : r<1347) :
    Strip (frame (run x 14285) r) (-2231+↑(1348:Nat)) 2
      (Receiver.pair plan 1347 (13623+r)) := by
  have p : Ready x (route reader 1347 ((step k).west
      (carry 8 (Stream.tape program (k+1))))) i := g
  have a := (routed p (by decide)).sent
  intro j v
  have h := a.fence (t:=13623+r) (j:=plan.rail 1347-2+↑j)
    (by change 13623+r≤14970;omega) (by omega) (by omega)
  rw [frame,start,Fir.view_run,view,←run_add,show 662+(13623+r)=14285+r by omega] at h
  have b : plan.rail 1347= -13859 := rfl
  rw [frame,←run_add,show -2231+↑(1348:Nat)+↑j+↑r=
    -645+(plan.rail 1347-2+↑j+↑(13623+r:Nat)) by omega,h,Receiver.pair]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero]
    exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  rw [show plan.rail 1347-2+↑(1:Nat)=plan.rail 1347-1 by omega]
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem along (g : With x i k) (l : t<1347) :
    run x (14285+t) sensor=lane.testBit t := by
  have a : Has (frame (run x 14285) 1347) (-2231) 1348 (reader.calm >>> 311) := by
    intro j h
    rw [Nat.testBit_shiftRight,(setup g).2 _ (by change _<1661;omega),view,frame,←run_add]
    congr 1;omega
  have r := (fenced laneProof (by decide) (by decide) (boundary g) a).2 t l
  rw [←run_add] at r
  exact r.symm

theorem front (g : With x i k) (l : t<312) :
    run x (15632+t) sensor=face.testBit t := by
  have p := (setup g).2.after t (m:=312-t) (by change _≤1661;omega)
  have v := p (311-t) (by omega)
  rw [Fir.view_run,view,←run_add,show -1195+(0+↑t+↑(311-t:Nat))=sensor by unfold sensor;omega] at v
  rw [←v]
  by_cases b : t<311
  · exact (probeAt faceProof.1 (by decide) b).symm
  rw [show t=311 by omega]
  exact faceProof.2.symm

theorem collected (g : With x i k) (l : t<1048) :
    run x (15944+t) sensor=(receipt (decide (k%3=2))).testBit t := by
  have a : Has (frame (run x 15944) 1048) (-1932) 1049
      (payload (decide (k%3=2)) >>> 388) := by
    intro j h
    rw [Nat.testBit_shiftRight,packet g _ (by omega),frame,←run_add]
    congr 1;omega
  have edge (r : Nat) (b : r<1048) :
      Strip (frame (run x 15944) r) (-1932+↑(1049:Nat)) 2 (reader.clock (312+r)) := by
    intro j u
    have e := (setup g).pairs quiet (by have := Apex.range i;omega) readerAligned.1
      (recognized i) (312+r) (by change _<1360;omega) j u
    rw [frame,Fir.view_run,view,←run_add,show 15632+(312+r)=15944+r by omega] at e
    rw [frame,←run_add,←e]
    congr 1;omega
  have v := (fenced (receiptProof _) (by decide) (by decide) edge a).2 t l
  rw [←run_add] at v
  exact v.symm

theorem landed (g : With x i k) (l : t<388) :
    run x (16992+t) sensor=finish.testBit t := by
  have a := (packet g).after t (m:=389-t) (by omega) (388-t) (by omega)
  rw [←run_add,show -1272+↑t+↑(388-t:Nat)=sensor by unfold sensor;omega] at a
  exact a.symm.trans (probeAt (finishProof _) (by decide) l).symm

end Rule30.TagRelay.Apex.Tag.Short
