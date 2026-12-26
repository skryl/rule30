import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerThreeBoard

/-! Select a NAND or masked write on the two low sum bits. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.ThreeBit
open Meter (strip)
variable {x : Row} {n m : Nat} {p q : Bool} {s : RingScan.Tape}

theorem guardTable : ∀m : Fin 8,∀a : Bool,
    (result m.val a).testBit 6=(if a then low (m.val+a.toNat) else !(low (m.val+a.toNat) ^^ upper (m.val+a.toNat))) :=
  by decide +kernel

theorem guardBit (m : Nat) (a : Bool) :
    (result m a).testBit 6=(if a then low (m+a.toNat) else !(low (m+a.toNat) ^^ upper (m+a.toNat))) := by
  have e := guardTable ⟨m%8,by omega⟩ a
  dsimp only [result,base,phase,pass] at e ⊢
  rw [show (24*(m%8)+30*a.toNat)%64=(24*m+30*a.toNat)%64 by omega,
    show low (m%8+a.toNat)=low (m+a.toNat) by unfold low;congr 2;omega,
    show upper (m%8+a.toNat)=upper (m+a.toNat) by unfold upper low;congr 2;omega] at e
  exact e

theorem nand {a : Bool} (h : Strip x n 8 (result m a)) :
    strip (frame x 1) n 6=(if a then (!low (m+a.toNat) && upper (m+a.toNat)) else !(low (m+a.toNat) && upper (m+a.toNat))) := by
  have t := bits m a
  change ∀i<8,strip x n i=_ at h
  rw [Meter.Packet.tick _ _ 4,h 6 (by decide),h 5 (by decide),h 4 (by decide),
    guardBit,t.2.1,t.1]
  generalize low (m+a.toNat)=d;generalize upper (m+a.toNat)=e;cases a <;> cases d <;> cases e <;> decide

theorem nandOutput (w : List Bool) (p q : Bool) :
    let x := board w p q
    let a := decision w x
    let t := tick w a
    let m := w.count true+a.toNat
    run x (t+1) (↑t-33409)=(if a then (!low m && upper m) else !(low m && upper m)) := by
  have h := nand (execute w p q).2
  dsimp only at h ⊢
  rw [←Ruler.add] at h
  simp only [Meter.strip,Ruler.frame] at h
  generalize tick w (decision w (board w p q))=t at h ⊢
  rw [show -↑(33404+6:Nat)+↑(t+1:Nat)=(↑t-33409:Int) by omega] at h
  exact h
end Dial.ThreeBit
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
