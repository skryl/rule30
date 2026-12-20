import Rule30.GridRevisitVisitQuadPulsePower
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchRelease

/-!
This receiver uses the physical Toffoli output on the way to the new field marker. Forcing the output to either value selects the new marker with every other raw site unchanged. The unedited and edited executions preserve the same arbitrary next operand.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Switch
open Arithmetic (Agree)
open Power (epoch)

theorem receiver (h b c : Bool) (s : Tape) :
    Receiver (board b c s) h 144 192 (writeC h b c) s := by
  intro x n;exact release

theorem contactReceiver (h b c : Bool) (s : Tape) :
    ContactReceiver (board b c s) h 46 39 98 192 s := by
  intro x n;exact receive

theorem physical (r j : Nat) (b c h : Bool) (s : Tape) :
    let x := deck (192+r) j (board b c s) h
    let n := port (192+r) j
    let m := rounds (192+r) j
    let t := contactDate m
    let v := location t n
    steps x (date (m-1)) (n+38)=(!b) ∧ steps x (date m) (n+38)=b ∧
    Rule30.run (row x) t v=(!h) ∧
    Rule30.run (row x) (t+1) (v-1)=writeC h b c ∧
    Rule30.run (row x) (t+2) (v-2)=(!writeC h b c) ∧
    Running (steps x (date m+144)) (n+192) 0 (writeC h b c) ∧
    Agree r (drop (steps x (date m+144)) (n+192)) s := by
  simpa only [writeE,Bool.false_xor,if_true] using
    joint (r:=r) (receiver h b c s) (b:=b) (c:=c) (role b c s) (by omega) j

theorem change (r j : Nat) (b c h z : Bool) (s : Tape) :
    let x := deck (192+r) j (board b c s) h
    let n := port (192+r) j
    let m := rounds (192+r) j
    let y := set x n (date m+46) 39 z
    Running (steps y 98) (n+192) 0 z ∧ Agree r (drop (steps y 98) (n+192)) s :=
  chosen (contactReceiver h b c s) r j z

theorem command (i : Nat) (b c h : Bool) (s : Tape) :
    let x := Power.load i (board b c s) h
    let n := Power.start i
    let t := contactDate (Power.length i)
    let v := location t n
    steps x (date (Power.length i-1)) (n+38)=(!b) ∧ steps x (epoch i) (n+38)=b ∧
    Rule30.run (row x) t v=(!h) ∧
    Rule30.run (row x) (t+1) (v-1)=writeC h b c ∧
    Rule30.run (row x) (t+2) (v-2)=(!writeC h b c) ∧
    Running (steps x (epoch i+144)) (n+192) 0 (writeC h b c) ∧
    drop (steps x (epoch i+144)) (n+192)=s := by
  obtain ⟨u,p,f⟩ := Power.generated (a:=board b c s) (b:=b) (c:=c) (role b c s) i h
  obtain ⟨g,r,v⟩ := observe f
  simp only [writeE,Bool.false_xor,if_true] at v
  exact ⟨u,p,g,r,v,Power.fresh (receiver h b c s) i⟩

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
