import Rule30.TransitDriftStrip
import Rule30.CompassQueueAlarmEdge

/-!
Two always-visible adjacent differences on the one-entry Queue.
The first 2^20 phases on ray -43 were certified independently in
CompassQueueAlarmEdge. Integrate the update at ray -44 through the
next tick and verify the recurrence and the two endpoint bits.
-/
namespace Rule30.Transit.Drift.Binary
open Rotor.Front.Pair.Compass
open Queue.Alarm (seed seed_bit col col_bit roll period integrate)
open Ruler (frame)
open Plan.Packed (ones)

def next := integrate (ones (period+1)) ((col 49 ||| col 48) <<< 1) 20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem checked :
    (roll (2^19) (col 49) ^^^ col 49) &&& ones period=ones period ∧
    next.testBit 0=false ∧ next.testBit period=true ∧
    (next >>> 1) &&& ones period=(next ^^^ (col 49 ||| col 48)) &&& ones period := by
  decide +kernel

theorem first (t : Nat) :
    frame seed (t+2^19) (-43)≠frame seed t (-43) := by
  have b := Nat.mod_lt t Queue.Alarm.positive
  have e := Queue.Alarm.ones_hit checked.1 b
  rw [Nat.testBit_xor,Queue.Alarm.roll_bit _ _ b,Nat.add_mod_mod,Nat.add_comm] at e
  rw [show (-43:Int)=6-↑(49:Nat) by decide,col_bit _ _ (by decide),col_bit _ _ (by decide)]
  intro h
  rw [h,Bool.xor_self] at e
  contradiction

theorem trace (t : Nat) (h : t≤period) :
    frame seed t (-44)=next.testBit t := by
  induction t with
  | zero => rw [Ruler.origin,checked.2.1,seed_bit];decide
  | succ t ih =>
    have e := congrArg (fun v : Nat => v.testBit t) checked.2.2.2
    have f : t<period := h
    dsimp only at e
    rw [Nat.testBit_and,Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true f,
      Bool.and_true,Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_or,
      Nat.add_comm 1] at e
    have g := col_bit t 49 (by decide)
    have u := col_bit t 48 (by decide)
    rw [Nat.mod_eq_of_lt f] at g u
    rw [Ruler.add,frame,run,run,step,localRule,
      show (-44:Int)+↑(1:Nat)-1= -44 by decide,
      show (-44:Int)+↑(1:Nat)+1=6-↑(48:Nat) by decide,
      show (-44:Int)+↑(1:Nat)=6-↑(49:Nat) by decide,ih (by omega),g,u,e]

theorem front : Rightmost (frame seed period) seed (-44) := by
  constructor
  · rw [trace _ (Nat.le_refl _),checked.2.2.1,seed_bit];decide
  intro i hi
  by_cases u : i≤6
  · have a := col_bit period (6-i).toNat (by omega)
    have b := col_bit 0 (6-i).toNat (by omega)
    rw [Ruler.origin,Nat.zero_mod] at b
    rw [Nat.mod_self] at a
    rw [show (6:Int)-↑(6-i).toNat=i by omega] at a b
    exact a.trans b.symm
  have v : ∀ j>(3:Int),seed j=false :=
    fun j hj => by rw [seed_bit,decide_eq_false (by omega)]
  rw [(Pulse.dark v period).2 i (by omega),v i (by omega)]

theorem second (t : Nat) :
    frame seed (t+2^20) (-44)≠frame seed t (-44) := by
  rw [Nat.add_comm,Ruler.add]
  exact (Ruler.front front t).1

end Rule30.Transit.Drift.Binary
