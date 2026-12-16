import Rule30.QueueVetoParityLive

/-! Program a single reference calibration for all candidate
commands, independently of the eventual input or outcome. At
each command the newly generated raw tap gives the source
head XOR the command phase. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def anchor := lay (-1) 0 1
theorem top : Top anchor 0 1 := Queue.Tower.Sentry.Canal.upper _ _ _

theorem dyadic (j : Nat) : 2^j%13≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

def ref : Clock where
  x := anchor
  d := 0
  P := 1
  E := 0
  B j := Copper.locate anchor 0 (-1) (1*2^j)
  H i h := top.returns (k:=0) (by decide +kernel) i (by omega)
  L j := Copper.found (lower (-1) 0 1) (by decide) (by rw [Nat.one_mul];exact dyadic _)

def test (k j : Nat) := ref.row (k+2^j*3) (ref.tap (j+1))
def offset : Nat → Nat
  | 0 => 0
  | n+1 => if test (offset n) n=odd n then offset n else offset n+2^(n+1)

theorem calibrated (n j : Nat) (l : j<n) : test (offset n) j=odd j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [offset]
    rcases Nat.eq_or_lt_of_le (show j≤n by omega) with rfl|e
    · split
      · assumption
      rename_i a
      rw [test,Nat.add_right_comm,Bool.eq_not_of_ne (ref.front _ _).1,←test]
      exact (show ∀ x y : Bool,x≠y → (!x)=y by decide) _ _ a
    split
    · exact ih e
    rw [test,Nat.add_right_comm,(ref.front _ _).2 _ (ref.decreasing (by omega)),←test]
    exact ih e

def Shape (j a : Nat) (b : Bool) := ∃ u, a=2^j*(3+2*b.toNat+4*u)

theorem selected {j a n : Nat} {b : Bool} (l : j<n) (h : Shape j a b) :
    ref.row (offset n+a) (ref.tap (j+1))=(odd j ^^ b) := by
  obtain ⟨u,rfl⟩ := h
  have k : 2^j*(3+2*b.toNat+4*u)=2^j*3+2^(j+1)*(b.toNat+2*u) := by
    rw [Nat.pow_succ,Nat.mul_assoc (2^j),←Nat.mul_add]
    congr 1
    omega
  rw [k,←Nat.add_assoc,ref.stride,←test,calibrated n j l]
  cases b <;> simp [Bool.toNat] <;> omega

theorem codeShape {j q : Nat} (g : q%4=1) (b : Bool) (v : Word) :
    Shape j (q*age j (b::v)) b := by
  obtain ⟨d,e⟩ : ∃ d,q=1+4*d := ⟨q/4,by omega⟩
  rw [age,Nat.mul_left_comm,e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  refine ⟨1+body v+d*(2*body (b::v)+5),?_⟩
  congr 1
  rw [body]
  omega

theorem xor (w : Word) (b : Bool) : bit w b=odd (total (b::w)) := by
  rw [bit,total]
  cases b
  · simp [Bool.toNat]
  by_cases h : total w%2=1 <;> simp [odd,Bool.toNat,h] <;> omega

end Rule30.QueueVeto.Parity
