import Rule30.TrackSpoolQuadState

/-! A six-row inverse scan can rotate four carries, interchange
either pair with a prescribed low bit, and report both bits on
the terminal word. The words are written east to west. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open RingScan.Carry
open Cross (cross Column)
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 6000

def bits (s : String) : Word := s.toList.map (· == '1')
def east : Column := [hot,hot,warm,hot,cold,hot]
def code : Q → Column
  | ⟨false,false⟩ => [cold,cold,hot,hot,warm,hot]
  | ⟨true,false⟩ => [warm,hot,cold,cold,hot,hot]
  | ⟨false,true⟩ => [cold,cold,hot,hot,warm,cold]
  | ⟨true,true⟩ => [warm,hot,cold,cold,hot,warm]

def lead (p : Bool) := if p then bits "00100001" else bits "10100110"
def token (b : Bool) := bits "001100011000001111110" ++ b :: bits "1100110000000011"
def back := bits "00110110000001110110001101100000110011"
def adjust : Bool → Bool → Word
  | false,false => token true
  | true,false => bits "00000110000000110001101111100000110011"
  | false,true => bits "00110001100011101101100000000110000011"
  | true,true => bits "00000000110000000011001101100000110011"
def terminal := token true ++ bits "111"
def lamp (q : Q) (b : Bool) := (cross (code q) (token b)).2

theorem start (p : Bool) : (lead p).length=8 ∧ (cross east (lead p)).1=code (initial p) := by
  cases p <;> decide +kernel

theorem tokenWidth (b : Bool) : (token b).length=38 := by rfl

theorem switch (q : Q) (b : Bool) :
    (cross (code q) (token b)).1=code (if b then q else rotate q) ∧
    (lamp q b)[35]?=some (decide (q=⟨false,false⟩ ∧ b=true)) ∧
    (lamp q b)[29]?=some (decide (q=⟨true,true⟩ ∧ b=false)) ∧
    (lamp q b)[18]?=some false := by
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> decide +kernel

theorem reverse (q : Q) : (cross (code (rotate q)) back).1=code q := by
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> decide +kernel

theorem adjustWidth (a b : Bool) : (adjust a b).length=38 := by
  cases a <;> cases b <;> rfl

theorem correct (q : Q) (a b : Bool) :
    (cross (code q) (adjust a b)).1=code (flip a b q) := by
  rcases q with ⟨i,j⟩
  cases i <;> cases j <;> cases a <;> cases b <;> decide +kernel

theorem done (q : Q) :
    (cross (code q) terminal).2[40]?=some q.lo ∧
    (cross (code q) terminal).2[12]?=some q.hi := by
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> decide +kernel

/-- The mutable site reports the complement two ticks before
the return, independently of all earlier letters. -/
theorem edge (q : Q) (b : Bool) :
    (cross ((code q).take 2) (token b)).2[21]?=some (!b) ∧
    (token b)[21]?=some b := by
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> decide +kernel

end Rule30.TrackSpool.Quad
