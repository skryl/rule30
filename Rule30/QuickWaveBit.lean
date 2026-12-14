import Rule30.QuickLaunch

/-!
A single raw cell in the right periodic tail can send a wave.
The verifier uses a finite transient of 1,764 ticks. The remaining
distance and the duration of the run are unbounded.
-/
namespace Rule30.Quick.Seven

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem one : Launch 118 8 1764 110 29 := by decide +kernel

theorem solitary (n : Nat) {x : Row} (h : Loaded x 118 n 8) :
    First x (9624+70*n) := by
  rw [show 9624+70*n=1764+(20+70*(n+110+2)) by omega]
  exact h.first one

def location (n : Nat) := 1788+15*n
def wire (n : Nat) (b : Bool) : Row := fun i =>
  if i=↑(location n) then b else base 0 i

theorem raw_low (n : Nat) : base 0 (location n)=false := by
  rw [base,show ((↑(location n):Int)%15).toNat=3 by unfold location;omega]
  rfl

theorem off (n : Nat) : wire n false=base 0 := by
  funext i
  rw [wire]
  split
  · next e => rw [e,raw_low]
  rfl

theorem high (n : Nat) : wire n true=launch (offset 118 n) 8 := by
  funext i
  rw [wire,launch,signal]
  split
  · next e =>
      rw [e,raw_low,show (↑(location n):Int)-↑(offset 118 n)=3 by unfold location offset;omega]
      rfl
  rename_i u
  split
  · simp
  rw [show (8:Nat).testBit (i-↑(offset 118 n)).toNat=false from
    Nat.testBit_two_pow_of_ne (n:=3) (by unfold location offset at *;omega),Bool.xor_false]

theorem access (n : Nat) (b : Bool) : wire n b (location n)=b := by simp [wire]

theorem delay (n : Nat) : First (wire n true) (9624+70*n) := by
  rw [high]
  exact solitary n (fun _ _ => rfl)

theorem detects (n : Nat) (b : Bool) : Watched.alarm.eventually (wire n b) ↔ b=true := by
  cases b with
  | false =>
    rw [off]
    exact iff_of_false (fun ⟨t,p⟩ => quiet t (by rwa [←advance])) (by decide)
  | true => exact iff_of_true ⟨_,(delay n).1⟩ rfl

end Rule30.Quick.Seven
