import Rule30.TagRelayApexReturn
import Rule30.TagRelayApexSensor

/-! Two trajectories with the same control have identical western traces up to the moment of receipt. The only possible difference at the sensor is the isolated phase-5 pulse. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

open Routing.Op (LeftEq)
open Holly.Home.Nine (frameView)

def Backing (x : Row) (n : Nat) (i : Nibble) (y : Row) :=
  Corridor x n i ∧ LeftEq x (reader.arm plan west n y)

variable {x v y : Row} {i a : Nibble} {n t : Nat}

theorem backing (g : Ready x (route reader n y) i) (h : 148≤n) : Backing (start x) n i y :=
  ⟨routed g h,(launch g).1⟩

private theorem under_rail (n : Nat) : plan.rail n≤0 := by
  change -1736-9*(n:Int)≤0
  omega

theorem Backing.lower (g : Backing x n i y) (h : Backing v n a y)
    (l : t≤plan.date n) : ∀j,j<plan.rail n-2 → frame x t j=frame v t j := by
  induction t with
  | zero =>
    intro j e
    have := under_rail n
    rw [Ruler.origin,Ruler.origin,g.2 _ (by omega),h.2 _ (by omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<plan.rail n) : frame x t k=frame v t k := by
      by_cases b : k<plan.rail n-2
      · exact ih (by omega) k b
      rw [g.1.sent.fence (by omega) (by omega) u,h.1.sent.fence (by omega) (by omega) u]
    rw [Ruler.add,Ruler.add v,Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Backing.edge (g : Backing x n i y) (l : t<reader.ticks) :
    Strip (frame (plan.port x n reader.width) t) 0 2 (reader.clock t) := by
  have e := Receiver.prepared g.1.sent g.2 (under_rail n) readerAligned
  apply e.pairs quiet _ readerAligned.1 (recognized i) _ l
  change 9*delay i≤243
  have := range i
  omega

theorem Backing.shared (g : Backing x n i y) (h : Backing v n a y)
    (l : t≤reader.ticks) : ∀j,j<0 →
    frame (plan.port x n reader.width) t j=frame (plan.port v n reader.width) t j := by
  induction t with
  | zero =>
    intro j e
    have := readerAligned.1
    rw [Ruler.origin,Ruler.origin,
      Receiver.install g.1.sent g.2 (under_rail n) _ (by omega),
      Receiver.install h.1.sent h.2 (under_rail n) _ (by omega)]
  | succ t ih =>
    intro j e
    have eq (k : Int) (u : k<2) :
        frame (plan.port x n reader.width) t k=frame (plan.port v n reader.width) t k := by
      by_cases b : k<0
      · exact ih (by omega) k b
      rw [←show (0:Int)+↑k.toNat=k by omega,g.edge (by omega) _ (by omega),
          h.edge (by omega) _ (by omega)]
    rw [Ruler.add,Ruler.add (plan.port v n reader.width),Rotor.tick,Rotor.tick,
      eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem Backing.same (g : Backing x n i y) (h : Backing v n a y)
    (b : 1291≤n) (l : t≤plan.date n+1360) (d : t≠1453) :
    run x t (-239)=run v t (-239) := by
  by_cases r : plan.rail n-2≤ -239-↑t
  · rw [g.1.hears r (by omega),h.1.hears r (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases p : t≤plan.date n
  · have e := g.lower h p (-239-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  have u : plan.date n=1500+10*n := rfl
  have w : plan.rail n= -1736-9*↑n := rfl
  let s := t-plan.date n
  by_cases c : s≤n
  · have E : plan.date n+s=t := by unfold s;omega
    rw [←E,run_add,run_add v]
    apply light_cone
    intro j _ q
    have f := g.lower h (Nat.le_refl _) (j-↑(plan.date n)) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at f
  have W : reader.width=1661 := rfl
  let z := -239-↑t-(plan.rail n-↑reader.width)
  have f := g.shared h (t:=s) (by change s≤1360;unfold s;omega) z (by unfold z s at *;omega)
  rw [Transit.Plan.port,Transit.Plan.port,frameView,frameView,←Ruler.add,←Ruler.add,
    show plan.date n+s=t by unfold s;omega,
    show plan.rail n-↑reader.width+z= -239-↑t by unfold z;omega,
    frame,frame,Int.sub_add_cancel] at f
  exact f


end Rule30.TagRelay.Apex
