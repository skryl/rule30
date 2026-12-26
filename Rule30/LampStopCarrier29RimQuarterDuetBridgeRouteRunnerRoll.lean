import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerSpend

/-! Pull a complete quiet period through a Q-compatible strip.
The law applies to arbitrary western payloads. -/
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
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West carrier preload prep)
variable {x : Row} {s : RingScan.Tape} {n p q w m t z : Nat}

def roll (p : Nat) := preload (carrier p 29)

theorem mock (s : RingScan.Tape) (p : Nat) :
    ∃x,West x 2=s ∧ Quiet x 2 p := by
  let y := frame (Carrier29.board false []) (6+p)
  have g : Quiet y 2 p := later (p:=23) (Carrier29.silent [] []) (by omega)
  let x : Row := fun i => if i≤ -2 then s (-i-2).toNat else y i
  refine ⟨x,?_,?_⟩
  · funext j
    change x (-↑(2+j:Nat))=_
    unfold x
    rw [if_pos (by omega),show (-(-↑(2+j:Nat))-2:Int).toNat=j by omega]
  have h : ∀i≥(-1:Int),x i=y i := by
    intro i l
    unfold x
    rw [if_neg (by omega)]
  intro t
  rw [←g t,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same h _ _ (by omega),Ruler.same h _ _ (by omega)]

theorem unwind (a : Before x n p 29) (l : 2≤n) :
    roll p (West (frame x 29) n)=West x n := by
  have y := Rearm.move l a.seen
  rw [show (carrier p 29).length=29 by simp [carrier]] at y
  rw [roll,y,preload,Repeat.unpacked]

theorem dropWest (x : Row) (n m : Nat) :
    West x (n+m)=drop (West x n) m := by
  funext i
  simp [West,drop,Nat.add_assoc]

theorem assemble (a : Strip x n m w) :
    West x n=Rec.concat w.testBit m (West x (n+m)) := by
  funext i
  rw [Rec.concat]
  split
  · exact a _ (by assumption)
  rw [dropWest,drop,Nat.add_sub_of_le (by omega)]

theorem rollStrip (f : Pass w m p q) (s : RingScan.Tape) :
    roll p (Rec.concat w.testBit m s)=Rec.concat w.testBit m (roll q s) := by
  obtain ⟨x,h,g⟩ := mock (Rec.concat w.testBit m (roll q s)) p
  have a : Strip x 2 m w := by
    unfold Strip
    rw [h]
    exact fun i l => if_pos l
  have b : Before x 2 p 29 := fun i _ => g i
  have y := (a.apply b.seen).residue f.reset
  rw [show (carrier p 29).length=29 by simp [carrier]] at y
  have z : West (frame x 29) (2+m)=s := by
    have u := Rearm.release (s:=s) (by omega) (f.carries a b).seen (by
      rw [dropWest,h,Rec.tail];rfl)
    rw [show (carrier q 29).length=29 by simp [carrier]] at u
    exact u
  rw [←z,←assemble y,unwind b (by omega),h,z]

theorem splitPreload (u v : Trace) (s : RingScan.Tape) :
    preload (u++v) s=preload u (preload v s) := by
  have join (u v : Trace) (s : RingScan.Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
  rw [preload,List.reverse_append,join];rfl

theorem shiftPreload (h : (p+t)%29=q%29) (s : RingScan.Tape) :
    roll p (preload (carrier p t) s)=preload (carrier p t) (roll q s) := by
  have splitClock (p t q j : Nat) (e : (p+t)%29=q%29) :
      carrier p t ++ carrier q j=carrier p (t+j) := by
    apply List.ext_getElem (by simp [carrier])
    intro i l g
    by_cases v : i<t
    · rw [List.getElem_append_left (by simp [carrier,v])]
      simp only [carrier,List.getElem_map,List.getElem_range]
    rw [List.getElem_append_right (by simp [carrier];omega)]
    simp only [carrier,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    apply clock_congr
    omega
  rw [roll,roll,←splitPreload,←splitPreload,
    splitClock p 29 p t (by omega),splitClock p t q 29 h,Nat.add_comm 29]

theorem rollPrep (f : Pass w m p q) (e : (q+t)%29=0) (s : RingScan.Tape) :
    roll p (prep w m (carrier q t) s)=prep w m (carrier q t) (roll 0 s) := by
  rw [prep,rollStrip f,shiftPreload (q:=0) e];rfl

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
