import Rule30.ForwardLoomBobbinCounter
import Rule30.ForwardLoomBobbinSwitchPacket

/-! One phase change at the fourth reading exposes the generated high
register as the next cursor choice. A bank of neutral packets on each
path emits any prescribed tape on that path only. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open Action (act below)
open Switch (Holds)
set_option Elab.async false

def inlet (a : Bool) : Tape := if a then [4,2,2,1,2] else [4,1,1,3,4]
def outlet (a : Bool) : Tape := if a then [2,2,1,2,0] else [1,1,3,4,3]
def last (a : Bool) : Digit := if a then 0 else 3

def packet (b : Bool) (r : Digit) : Tape :=
  match b,r.val with
  | false,0 => decode 63 22022334111414011134333002222113421111433300222202200002220000
  | false,1 => decode 64 220222000020020002220002220300002112212221011343332200002220000
  | false,2 => decode 63 22022200002000300002220000112022221343313002222022200002220000
  | false,3 => decode 59 2202222300002234011134333002222113421111413433200002220000
  | false,_ => decode 61 220222230000222212122221111222200022221134211114334322220000
  | true,0 => decode 58 220222230211112221200011222211112221134134332200002220000
  | true,1 => decode 68 2202222300002220000220122221200001120222211222211134243330002220000
  | true,2 => decode 63 22022200002000300002220000112000022211342111213433200002220000
  | true,3 => decode 59 2202222300002212212111122221221111222113431332200002220000
  | true,_ => decode 62 2202220000200200023200022221111222113421111413433200002220000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem piece (a b : Bool) (r : Digit) :
    Holds (outlet a) (packet b r) (if a=b then [r] else []) := by
  apply Scale.pass.sound
  have f : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases f r with rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel

theorem bank (a b : Bool) (w : Tape) :
    Holds (outlet a) (w.flatMap (packet b)) (if a=b then w else []) := by
  induction w with
  | nil => cases a <;> cases b <;> exact ⟨rfl,rfl⟩
  | cons r w ih =>
    have h := (piece a b r).append ih
    rw [List.flatMap_cons]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at h
      exact h
    rw [if_neg e,if_neg e] at h
    exact h

def program (u v : Tape) := u.flatMap (packet false) ++ v.flatMap (packet true)

theorem branch (a : Bool) (u v : Tape) :
    Holds (outlet a) (program u v) (if a then v else u) := by
  have h := (bank a false u).append (bank a true v)
  cases a <;> simpa [program] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
