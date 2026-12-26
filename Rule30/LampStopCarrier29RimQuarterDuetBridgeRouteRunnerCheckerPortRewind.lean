import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortPhase

/-! Remove each waiting strip from the inverse loader, accounting
for its clock shift. This also isolates the variable gate bits. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open Rearm (carrier preload prep)
variable {x : Row} {s t : RingScan.Tape} {w m p q a b k z n : Nat}

/-- Preload through a returning clock strip with an arbitrary number of ticks.
No bounded-prefix assumption on the downstream continuation. -/
theorem skip (f : Pass w m p q) (h : (a+k)%29=0) (s : RingScan.Tape) :
    drop (preload (carrier (p+a) k) (Rec.concat w.testBit m s)) m =
      preload (carrier (q+a) k) s := by
  obtain ⟨x,g,e⟩ := mock (Rec.concat w.testBit m (preload (carrier q (a+k)) s)) p
  have u : Strip x 2 m w := by rw [Strip,g];exact fun i l => if_pos l
  have d := f.silent u e
  have z := Rearm.release (n:=2+m) (by omega)
    (Before.seen (p:=q) (t:=a+k) (fun i _ => d i)) (s:=s)
    (by rw [dropWest,g,Rec.tail])
  rw [show (carrier q (a+k)).length=a+k by simp [carrier]] at z
  have y := f.still u (t:=a+k) (fun i _ => e i)
  rw [h] at y
  have b : West (frame x (a+k)) 2=Rec.concat w.testBit m s := by
    rw [←z];exact assemble y
  have c := rewind (n:=2) (by omega) (Before.short (t:=k) (i:=k)
    (p:=p+a) (x:=frame x a) (fun i _ => later e (t:=a) (z:=p+a) (by omega) i) (by omega))
  have v := rewind (n:=2+m) (by omega) (Before.short (t:=k) (i:=k)
    (p:=q+a) (x:=frame x a) (fun i _ => later d (t:=a) (z:=q+a) (by omega) i) (by omega))
  rw [←Ruler.add,b] at c
  rw [←Ruler.add,z] at v
  rw [←c,←dropWest,v]

theorem combine (h : (a+k)%29=b%29) (s : RingScan.Tape) (r : Nat) :
    preload (carrier a k) (preload (carrier b r) s)=preload (carrier a (k+r)) s := by
  rw [←splitPreload]
  apply congrArg (fun z => preload z s)
  apply List.ext_getElem (by simp [carrier])
  intro i l g
  by_cases v : i<k
  · rw [List.getElem_append_left (by simp [carrier,v])]
    simp only [carrier,List.getElem_map,List.getElem_range]
  rw [List.getElem_append_right (by simp [carrier];omega)]
  simp only [carrier,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  apply clock_congr
  omega

def clocked (a k : Nat) (s : RingScan.Tape) := preload (carrier a k) s

theorem tile (f : Pass w m 0 q) (h : (a+k)%29=0) (s : RingScan.Tape) (r : Nat) :
    drop (clocked a k (Rearm.prep w m (carrier q r) s)) m=clocked (q+a) (k+r) s := by
  unfold clocked Rearm.prep
  have b := skip f h (preload (carrier q r) s)
  rw [Nat.zero_add] at b
  rw [b,combine (by omega)]

theorem cut (s : RingScan.Tape) (m n : Nat) : drop s (m+n)=drop (drop s m) n := by
  funext i
  simp [drop,Nat.add_assoc]

theorem front (h : (a+k)%29=0) (s : RingScan.Tape) :
    drop (clocked a k (Pilot.setup true s)) 2075=clocked (5+(10+a)) (k+976+488) s := by
  have e := skip firstPass h
  simp only [Nat.zero_add] at e
  have u (v : RingScan.Tape) :
      drop (clocked (5+a) k (Rearm.prep (Carrier29.word false 5) 715 (carrier 10 976) v)) 715=
        clocked (10+a) (k+976) v := by
    unfold clocked Rearm.prep
    rw [skip secondPass h,combine (by omega)]
  rw [show 2075=715+715+645 by decide, cut,cut]
  change drop (drop (drop (preload (carrier a k) (Pilot.pad (Pilot.load true s))) 715) 715) 645=_
  rw [Pilot.pad,e]
  change drop (drop (clocked (5+a) k _) 715) 645=_
  rw [u]
  exact tile pilotPass (by omega) s 488

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
