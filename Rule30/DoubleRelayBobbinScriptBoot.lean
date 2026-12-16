import Rule30.DoubleRelayBobbinScriptBootCode

/-! A logarithmic bound in both input counter values for the same fixed eight appendants, including the literal bit framing. The program table contributes a quadratic term independent of both counters. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Boot

set_option Elab.async false

theorem payloadBound : payload.length≤64424902656 := by
  have h := alphabet.capacity_tight machine (r:=2) (fun b x => Deck.small program x b)
  rw [base] at h
  rw [payload,Track.Alphabet.program_length,Track.Alphabet.size,base]
  exact Nat.mul_le_mul_left _ h

theorem sourceBound : ((List.ofFn source.rules).map List.length).sum≤515399221304 := by
  rw [rules,Track.Shape.total]
  have := payloadBound
  omega

variable {m : Nat} (p : Table m) (s : State m)

theorem size :
    (cells p s).length=
      13+4*((digits s.x).length+(digits s.y).length)+2*s.pc.val+2*(tape p).length := by
  rw [cells,Deck.length_input]
  change 2*(1+1+1+(attach s.x s.y s.pc.val (tape p)).length)+1=_
  rw [attached]
  omega

def ceiling (m x y : Nat) := 20+4*(x.log2+y.log2)+4*(m*m)+12*m

theorem cellBound : (cells p s).length+1≤ceiling m s.x s.y := by
  rw [size,ceiling]
  have a := width s.x
  have b := width s.y
  have h := tape_length p
  have l := s.pc.isLt
  rw [Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_comm m 5] at h
  omega

theorem inputBound : (input p s).length≤515400531968*ceiling m s.x s.y := by
  have h := alphabet.literal_bound machine (cells p s)
  have l : alphabet.size machine≤64424902656 := by
    have u := payloadBound
    rwa [payload,Track.Alphabet.program_length] at u
  rw [base,Nat.mul_comm _ (alphabet.size machine+20*8192),←Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul (by omega) (cellBound p s))

end Rule30.DoubleRelay.Bobbin.Script.Boot
