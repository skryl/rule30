import Rule30.LampStopQuintDigitDown

/-!
Four beats on the same stock expose the next digit after 33 ticks.
This is an alternative cut, before four full stationary decrements.
-/
namespace Rule30.LampStop.Quint.Digit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

def next (r : D) : D := ⟨(r.val+1)%5,by omega⟩
def advance (r : D) (b : Bool) := b ^^ (r != 4)
def plate : Nat := 0x2e3c185261df
def afterFour := digits "212121210212020"
def rewind := digits "020212121210212020212121210212020"
def rise (s : Tape) := Rec.concat plate.testBit 48 (Repeat.unscan rewind s)

def quartet (r : D) (b : Bool) : Forward.Track :=
  let r₁ := prev r
  let b₁ := beat r b
  let r₂ := prev r₁
  let b₂ := beat r₁ b₁
  let r₃ := prev r₂
  let b₃ := beat r₂ b₂
  [path r b, ⟨10,gain r₁,digits "210212020212121",lead r₂ b₂⟩,
    ⟨10,gain r₂,digits "121210212020212",lead r₃ b₃⟩,
    ⟨10,gain r₃,afterFour,lead (next r) (advance r b)⟩]

theorem quartet_ok (r : D) (b : Bool) :
    Forward.inspect afterFour (lead (next r) (advance r b)) (quartet r b)
      plate (phase r) pulse (lead r b)=true := by
  revert r b
  decide +kernel

theorem riseAmount (i : Nat) (r : D) (b : Bool) :
    delay i r + Forward.gain (quartet r b) = 33+delay (i+(r==4).toNat) (next r) := by
  have e : ∀r : D, ∀b : Bool, phase r + Forward.gain (quartet r b) =
      33+15*(r==4).toNat+phase (next r) := by decide +kernel
  unfold delay
  have := e r b
  omega

theorem rotateFour : Rotation afterFour 33 rewind := by
  constructor <;> decide +kernel

theorem up {x s : Tape} {i n : Nat} {r : D} {b : Bool}
    (hn : 2≤n) (h : Ready x n i r b) (d : drop x n=rise s) :
    Ready (steps x 33) (n+48) (i+(r==4).toNat) (next r) (advance r b) ∧
    drop (steps x 33) (n+48)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have f := Primed.advance (s:=quartet r b) (k:=i) hn (quartet_ok r b) h w
  change Primed x (n+48) afterFour (delay i r + Forward.gain (quartet r b))
    (lead (next r) (advance r b)) at f
  rw [riseAmount] at f
  obtain ⟨a,p⟩ := rotateFour.shift f
  exact ⟨a,by rw [Repeat.before,p,e,Repeat.packed]⟩

end Rule30.LampStop.Quint.Digit
