import Rule30.BobbinHingePackets

/-! A fixed eight-digit prefix enables the fourth read. The associated bank is silent on the other three histories. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def guide : Tape := [1,1,4,4,0,3,1,1]
def lead : Case → Tape
  | .zero => [2,0,1,4,3,0]
  | .one => [3,2,2,3,3,2]
  | .up => [3,1,0,3,3,3]
  | .down => [2,2,0,3,1,2]

def letter (r : Digit) : Tape :=
  match r.val with
  | 0 => decode 75 33000111121011112111011112100001111210001110011112111000011112111133130000
  | 1 => decode 85 330001111210011000011112111100011112101101111210001110011112111000011112111133130000
  | 2 => decode 75 302223000011112111101111210001101111210001110011112111000011112111133130000
  | 3 => decode 60 33000111121001101111210001110001111221122100011133111130000
  | _ => decode 65 3300011112100110111121000111000111122112100011112111133111130000

theorem lead_eq (z : Case) : act guide ((outlet z).take 6)=lead z := by
  cases z <;> decide +kernel

theorem emit (z : Case) (r : Digit) :
    Holds (lead z) (letter r) (if z=.down then [r] else []) := by
  apply Fifo.Scale.pass.sound
  cases z <;> decide +revert +kernel

theorem endBank (z : Case) (w : Tape) :
    Holds (lead z) (w.flatMap letter) (if z=.down then w else []) := by
  induction w with
  | nil => rw [ite_self];exact ⟨Fifo.Action.none _,(Fifo.Drift.Sends.empty _).2⟩
  | cons r w ih =>
    have h := (emit z r).append ih
    rw [List.flatMap_cons]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at h
      exact h
    rw [if_neg e,if_neg e] at h
    exact h


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
