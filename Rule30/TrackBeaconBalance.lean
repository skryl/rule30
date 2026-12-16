import Rule30.TrackBeaconProjection
import Rule30.HiddenTileFirst

/-! A different physical preparation of precisely the failing
comparison program. Two genuine command bits per variable slot
suffice for a fixed thirteen-site detector, with no chosen visit. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin
open Residue.Deck (reverse smaller)
open HiddenTile
set_option Elab.async false

theorem payloadShape (u : Slots) :
    (payload u).length=2*u.length ∧ (payload u).count true+right u=u.length+left u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    rw [payload,List.flatMap_cons,List.length_append,List.count_append,←payload,ih.1,
      left,right,List.count_cons,List.count_cons,←left,←right,List.length_cons]
    cases a with
    | none => simp [pair];omega
    | some b => cases b <;> simp [pair] <;> omega

def tape (u : Slots) := raw reverse 0 u
def records (w : Word) := select reverse 0 w
def via (c : Encoding) (f : Word → Word) : Encoding where
  left := c.left
  right := c.right
  start w := c.start (f w)
  data w := c.data (f w)

def encode := via Balance.belowHalf records

theorem adapt (c : Encoding) (f : Word → Word) (w : Word) :
    (via c f).row w=c.row (f w) := rfl

def detects (w : Word) := Balance.detector.eventually (encode.row w)

theorem physical (w : Word) : encode.row w=Balance.belowHalf.row (records w) := adapt Balance.belowHalf records w

theorem prepared (u : Slots) : encode.row (tape u)=(Balance.code u.length).row (payload u) := by
  rw [physical,records,tape,project]
  have h : ((payload u).length+1)/2=u.length := by rw [(payloadShape u).1];omega
  change (Balance.code (((payload u).length+1)/2)).row _=_
  rw [h]

theorem comparison (u : Slots) : detects (tape u) ↔ left u<right u := by
  rw [detects,prepared,Balance.correct]
  have := (payloadShape u).2
  omega

variable {u : Slots} {x y : Nat}

theorem smallerCounts (g : Valid u x y) : left u<right u ↔ x<y := by
  rw [←Nat.succ_lt_succ_iff,Nat.succ_eq_add_one,Nat.succ_eq_add_one,g.X,g.Y]
  exact Nat.pow_lt_pow_iff_right (by decide)

theorem criterion (g : Valid u x y) : Stops (tape u) ↔ x<y :=
  (source reverse 0 g).trans (smaller _ _)

theorem equivalent (g : Valid u x y) : detects (tape u) ↔ Stops (tape u) :=
  ((comparison u).trans (smallerCounts g)).trans (criterion g).symm

theorem fixed (x y : Nat) :
    detects (Script.input reverse ⟨0,x,y⟩) ↔ Stops (Script.input reverse ⟨0,x,y⟩) := by
  rw [←normal]
  exact equivalent (legal x y)

theorem first (g : Valid u x y) (t : Nat) :
    Balance.firstAt (encode.row (tape u)) t ↔
      Stops (tape u) ∧ t=Balance.arrival (payload u) := by
  rw [prepared,Balance.reading,←equivalent g,detects,prepared,Balance.correct]

theorem visit (g : Valid u x y) (s : Stage) :
    detects (tape u) ↔ s.Notice clock (board clock Script.payload (command reverse 0 u)) :=
  (equivalent g).trans (s.notice clock (approaches reverse 0 g)
    (Script.alphabet.program_pos _)).symm

end Rule30.TrackBeacon.Shuffle
