import Rule30.DoubleRelayBobbinTrackSwitchbackJumpTideFlip
import Rule30.DoubleRelayBobbinTrackSwitchbackJumpSelect
import Rule30.PentaLogicAlarm

/-! A generated singleton from either the six-command XOR or NAND
table drives the next recurring Jump operation. The two operands
occupy one raw site each. The mode occupies two fixed sites. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}


namespace Circuit
open Rotor.Front.Pair.Compass Queue.Flare Penta
variable {w : Program} {p a : Bool}

def board (w : Program) (p a b : Bool) := Tide.install w 0 true 6872 (Logic.payload p a b)

theorem east (w : Program) (p a b : Bool) (i : Int) (h : 8≤i) :
    board w p a b i=Logic.row p a b (220099+i) := by
  rw [board,show i=8+(i-8) by omega,Tide.literal _ _ _ _ _ _ (by omega),Logic.row,
    show 220099+(8+(i-8))=Tidepool.start 6872+(i-8) by rw [Logic.port];omega,
    Tidepool.literal _ _ _ (by omega)]

theorem pins (w : Program) (p a b : Bool) (i : Int) :
    board w p a b i=if i=26 then a else if i=25 then b else
      if i=19 ∨ i=20 then p else board w false false false i := by
  by_cases h : i<8
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact Tide.common _ _ _ _ _ _ _ h
  rw [east _ _ _ _ _ (by omega),east _ _ _ _ _ (by omega),Logic.pins]
  simp only [show 220099+i=220125 ↔ i=26 by omega,show 220099+i=220124 ↔ i=25 by omega,
    show 220099+i=220118 ↔ i=19 by omega,show 220099+i=220119 ↔ i=20 by omega]

theorem region (w : Program) (p a b : Bool) (t : Nat) (i : Int) (h : 8+(t:Int)≤i) :
    run (board w p a b) t i=run (Logic.row p a b) t (220099+i) := by
  induction t generalizing i with
  | zero => exact east w p a b i h
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show 220099+i-1=220099+(i-1) by omega,show 220099+i+1=220099+(i+1) by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def scene (x : Row) : Needle.View := fun t i =>
  run x (32+2*t) (17+↑(Logic.ray i)+↑(32+2*t))

def observe (x : Row) (k : Nat) :=
  Needle.walk (Logic.program (x 19)) (scene x) 3 k

theorem sameScene (w : Program) (p a b : Bool) :
    scene (board w p a b)=Logic.scene p a b := by
  funext t i
  rw [scene,region _ _ _ _ _ _ (by omega),Logic.sample]
  congr 1;omega

theorem sameVisit (w : Program) (p a b : Bool) (k : Nat) :
    observe (board w p a b) k=Logic.observer (Logic.row p a b) k := by
  rw [observe,sameScene,pins,if_neg (by decide),if_neg (by decide),if_pos (by decide),Logic.visit]

theorem generated (w : Program) (p a b : Bool) :
    let x := board w p a b
    let k := (Logic.producer a b).val
    let e := (observe x k).extent
    e≤5 ∧ (observe x (k+1)).extent=6 ∧
    (Needle.write (Logic.program (x 19)) (scene x) k (observe x k))[5-e]?=
      some (Logic.output p a b) ∧
    observe x 5=⟨6,640⟩ ∧ run x 1312 1329=Logic.output p a b := by
  dsimp only
  simp only [sameVisit,sameScene]
  rw [pins _ _ _ _ 19,if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  have h := Logic.issue p a b
  refine ⟨h.1,h.2.1,h.2.2,Logic.shared p a b,?_⟩
  rw [region _ _ _ _ _ _ (by decide),show 220099+(1329:Int)=221428 by decide,Logic.contact]

def signal (p a b : Bool) := if p then !(a && b) else (a ^^ b)
def receiver (w : Program) (p a b : Bool) :=
  Tide.frameAt (run (board w p a b) 6872) true
def toggled (w : Program) (p a b : Bool) :=
  Tide.frameAt (Tide.modified w 0 true (Logic.payload p a b) 6872 1312 1329) true

theorem active (w : Program) (p a b : Bool) :
    Open w 0 (receiver w p a b) true ∧ receiver w p a b (site true)=signal p a b := by
  obtain ⟨q,u⟩ := Tide.openGate w 0 true (Logic.payload p a b) Logic.Channel.authorized.slot
  refine ⟨q,?_⟩
  rw [receiver,Tide.frameAt,view,show (6:Int)-site true+site true=6 by omega,board,u,
    Logic.Channel.ordinary (Logic.packed p a b),Logic.certificate,Bool.xor_false]
  cases p <;> cases a <;> cases b <;> decide

theorem altered (w : Program) (p a b : Bool) :
    Open w 0 (toggled w p a b) true ∧ toggled w p a b (site true)=(!signal p a b) := by
  obtain ⟨q,u⟩ := Tide.switched w 0 true (Logic.payload p a b) Logic.Channel.authorized
  refine ⟨q,?_⟩
  rw [toggled,Tide.frameAt,view,show (6:Int)-site true+site true=6 by omega,u,
    Logic.Channel.editedRead (Logic.packed p a b),Logic.certificate,Bool.xor_true]
  cases p <;> cases a <;> cases b <;> decide

theorem choose (g : Bool → Bool → Bool) (p a b : Bool) :
    Admit g (receiver (dispatch g) p a b) (signal p a b) ∧
    Admit g (toggled (dispatch g) p a b) (!signal p a b) :=
  ⟨enter (active ..).1 (active ..).2,enter (altered ..).1 (altered ..).2⟩

end Circuit
end Rule30.TrackChime.Switchback.Fork.Jump
