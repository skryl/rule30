import Rule30.TrackStackResult

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def stop (u : Word) (a : Nat) := depth u (level a)

/-- Proof specification only. Count prior first lows of one depth modulo two. -/
def visits (u : Word) (d : Nat) : Nat → Bool
  | 0 => false
  | t+1 => visits u d t ^^ decide (stop u (t+1)=d)

variable {u : Word} {j a b d : Nat}

theorem hits (w : 0<a) :
    stop u a=depth u j ↔ ∃m,a=2^j*(2*m+1) := by
  constructor
  · intro v
    rw [←TrackNext.monotone u v]
    exact odd a w
  rintro ⟨m,rfl⟩
  rw [stop,rank (location ..)]

theorem gap (l : a≤b) (f : ∀t,a<t → t≤b → stop u t≠d) :
    visits u d b=visits u d a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases z : a=b+1
    · rw [z]
    rw [visits,decide_eq_false (f _ (by omega) (by omega)),Bool.xor_false]
    exact ih (by omega) (fun t x y => f _ x (by omega))

theorem visit (u : Word) (j m : Nat) :
    visits u (depth u j) (2^j*(2*m+1)-1)=decide (m%2=1) := by
  have h := Nat.two_pow_pos j
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    exact gap (Nat.zero_le _) (fun t w g x => by
      obtain ⟨m,rfl⟩ := (hits w).mp x
      rw [Nat.mul_add,Nat.mul_one] at g;omega)
  | succ m ih =>
    let a := 2^j*(2*m+1)
    have w : 0<a := Nat.mul_pos h (by omega)
    have e : 2^j*(2*(m+1)+1)=a+2^j*2 := by
      unfold a;rw [←Nat.mul_add];congr 1
    have z : visits u (depth u j) (a+2^j*2-1)=visits u (depth u j) a := by
      apply gap (by omega)
      intro t p q x
      obtain ⟨k,rfl⟩ := (hits (by omega)).mp x
      have := Nat.lt_of_mul_lt_mul_left p
      have y : 2^j*(2*k+1)<2^j*(2*(m+1)+1) := by rw [e];omega
      have := Nat.lt_of_mul_lt_mul_left y
      omega
    have step : visits u (depth u j) a=(visits u (depth u j) (a-1) ^^ true) := by
      have y := (hits (u:=u) (j:=j) w).mpr ⟨m,rfl⟩
      conv => lhs;rw [←Nat.sub_add_cancel w,visits,Nat.sub_add_cancel w,decide_eq_true y]
    rw [e,z,step,show visits u (depth u j) (a-1)=_ from ih]
    by_cases v : m%2=1 <;> simp [v] <;> omega

end Rule30.TrackToggle
