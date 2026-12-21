import Rule30.TrackSpoolSpindlePortalShadeBinaryBank
import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
Independent input records for the quotient bank. Every source bit
selects one of two fixed 713-site words. Complete inverse pulses pass
through either word, so the shift needed for all the following data
is independent of that input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}
namespace Field
open Race.Guard.Stable
variable {s : Tape} {w : List Bool} {b : Bool}

def script (w : List Bool) := w.map Op.add
def bits (b : Bool) : Nat := if b then Race.plusBits else Race.minusBits
def record (b : Bool) := Repeat.unscan (pulse.take 4) (bits b).testBit
def line : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => Rec.concat (bits b).testBit 713 (line w s)
def deck : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => Rec.concat (record b) 713 (deck w s)
def lag (z : Tape) := Repeat.unscan (train pulse [] 33) z
def late : Nat → Tape → Tape
  | 0,s => s
  | i+1,s => lag (late i s)

theorem steadyBit (b : Bool) : Steady pulse pulse (bits b) 713 := by
  cases b
  · exact Race.Guard.Stable.base
  change Steady pulse pulse Race.plusBits 713
  apply steady <;> decide +kernel

theorem single (w : List Bool) (s : Tape) :
    Repeat.unscan pulse (line w s)=line w (Repeat.unscan pulse s) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [line,preserve (steadyBit b),ih,line]

theorem multiple (w : List Bool) (m : Nat) (s : Tape) :
    Repeat.unscan (train pulse [] m) (line w s)=line w (Repeat.unscan (train pulse [] m) s) := by
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [train,concat,single,ih,concat]

theorem loaded (w : List Bool) (s : Tape) :
    Restart.load (script w) s=line w (late w.length s) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [script,List.map_cons,Restart.load,Restart.Op.slot,Restart.room,
      ←show script w=w.map Op.add by rfl,ih,multiple,line,List.length_cons,late]
    cases b <;> rfl

theorem prepared (w : List Bool) (s : Tape) :
    Repeat.unscan (pulse.take 4) (line w s)=deck w (Repeat.unscan (pulse.take 4) s) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [line,Race.Guard.Stable.unpack (Race.Guard.Stable.part (steadyBit b) 4),ih,deck,record]

def western (n : Nat) := Repeat.unscan (pulse.take 4)
  (late n (load false (data false false (fun _=>false))))

theorem layout (w : List Bool) (a : Bool) :
    drop (boot (script w) a false false) 22=deck w (western w.length) := by
  unfold boot Contact.body Renew.adapter
  rw [show 22=3+19 by rfl,Rec.split,Rec.tail,Rec.tail,loaded,prepared]
  rfl

end Field
end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
