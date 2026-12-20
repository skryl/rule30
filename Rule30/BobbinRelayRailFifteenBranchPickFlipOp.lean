import Rule30.BobbinRelayRailFifteenBranchPickFlipCompile
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleHoldSet
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleHoldClear
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleToggleSet
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleToggleClear
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleWriteOne
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleWriteZero

/-!
Every command has 917 rays and contributes six baseline pulses.
One command adds a seventh pulse when the old marker bit is low.
Each command is restored exactly by every complete incoming pulse.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine.Op
open RingScan Carry Shadow.Control Counter Short.Growth
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def plate : Op → Tape
  | .hold => Cycle.Hold.plate
  | .toggle => Cycle.Toggle.plate
  | .pulseIf => Cycle.plate
  | .write true => Cycle.WriteOne.plate
  | .write false => Cycle.WriteZero.plate

def block (o : Op) := Shift.align o.plate

variable {x : Tape} {n i : Nat} {b : Bool}

theorem base (o : Op) (h : At x n (mark b)) (w : Window x n 833 o.plate) :
    At x (n+833) (Cycle.lead++line (o.next b) (5+o.gain b)) := by
  cases o with
  | hold =>
    cases b
    · exact provenFor lastFive_ok (s:=Cycle.Hold.pathClear) (w:=Cycle.Hold.bits)
        h w Cycle.Hold.checkedClear
    · exact provenFor lastFive_ok (s:=Cycle.Hold.pathSet) (w:=Cycle.Hold.bits)
        h w Cycle.Hold.checkedSet
  | toggle =>
    cases b
    · exact provenFor lastFive_ok (s:=Cycle.Toggle.pathClear) (w:=Cycle.Toggle.bits)
        h w Cycle.Toggle.checkedClear
    · exact provenFor lastFive_ok (s:=Cycle.Toggle.pathSet) (w:=Cycle.Toggle.bits)
        h w Cycle.Toggle.checkedSet
  | pulseIf => exact Cycle.base h w
  | write v =>
    have q := (At.take (a:=Short.mark) (b:=[if b then cold else hot]) h).1
    cases v
    · exact provenFor lastFive_ok (s:=Cycle.WriteZero.pathPath) (w:=Cycle.WriteZero.bits)
        q w Cycle.WriteZero.checkedPath
    · exact provenFor lastFive_ok (s:=Cycle.WriteOne.pathPath) (w:=Cycle.WriteOne.bits)
        q w Cycle.WriteOne.checkedPath

theorem recurrent (o : Op) : Cycle.Restoring o.plate := by
  cases o with
  | hold => exact Cycle.Hold.cycle
  | toggle => exact Cycle.Toggle.cycle
  | pulseIf => exact Cycle.cycle
  | write v => cases v
               · exact Cycle.WriteZero.cycle
               · exact Cycle.WriteOne.cycle

theorem run (o : Op) (h : At x n (line b i)) (w : Window x n 917 o.block) :
    At x (n+917) (line (o.next b) (i+6+o.gain b)) := by
  rw [show i+6+o.gain b=i+(5+o.gain b)+1 by omega]
  exact Shift.finish w (fun v => Cycle.carryAll h v o.recurrent o.base)

theorem split (o : Op) : Window x n 917 o.block ↔
    Window x n 833 o.plate ∧ Window x (n+833) 84 Shift.pair := by
  constructor
  · intro w
    refine ⟨fun j l => (w j (by omega)).trans (if_pos l),fun j l => ?_⟩
    rw [Nat.add_assoc,w _ (by omega),block,Shift.align,Rec.concat,if_neg (by omega),
      Nat.add_sub_cancel_left]
  rintro ⟨v,w⟩ j l
  rw [block,Shift.align,Rec.concat]
  split
  · exact v j (by omega)
  rw [show n+j=n+833+(j-833) by omega,w _ (by omega)]

theorem pairCycle :
    ∀ j : Fin 84,fillTrace Cycle.wing Shift.pair j.val=Shift.pair j.val := by
  decide +kernel

theorem preserve (o : Op) (h : At x n pulse) (w : Window x n 917 o.block) :
    Window (passes x 15) n 917 o.block := by
  obtain ⟨v,u⟩ := o.split.mp w
  have a : At x (n+833) Cycle.wing := (v.sweep h).trans o.recurrent.1
  exact o.split.mpr ⟨v.cycle h o.recurrent.2,u.cycle a pairCycle⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Machine.Op
