import Rule30.TrackAcreInverse

/-! The first three western neighbors return after eight spatial
periods. The bound follows from repeated XOR cancellation, without
enumerating the 97,904 intervening positions. -/
namespace Rule30.TrackAcre
open Rule30.Two.Feedback.Five
open Dwell (profile)
set_option Elab.async false

theorem front_bit (m : Nat) (a : Bool) :
    near m a 0=(profile (-57*↑m-1) ^^ a) := by
  have h := Dwell.address (zero m) (slot a profile) (slot false profile)
  have e : (zero m).length=m := List.length_replicate
  have p := (wire (x:=slot a profile) (b:=a) (y:=profile) (fun _ _ => rfl)).1
  have q := (wire (x:=slot false profile) (b:=false) (y:=profile) (fun _ _ => rfl)).1
  have g := Dwell.hold (m+1) (-57*↑m-1) (by omega)
  change load (zero (m+1)) profile _=_ at g
  rw [zeros,Dwell.append] at g
  change load (zero m) (slot false profile) _=_ at g
  dsimp only at h
  rw [p,q,Bool.xor_false,e,g] at h
  rw [near,vista,if_pos (by omega),show (-1:Int)-↑(0:Nat)-57*↑m= -57*↑m-1 by omega]
  exact (show ∀b c d : Bool,(b ^^ c)=d → b=(c ^^ d) by decide) _ _ _ h

private theorem base (m t : Nat) (a : Bool) (l : 17≤m) :
    near (m+12238*t) a 0=near m a 0 := by
  rw [front_bit,front_bit,profile,profile,if_pos (by omega),if_pos (by omega),
    Recurrent.ground,Recurrent.ground,if_pos (by omega),if_pos (by omega)]
  apply congrArg (fun u => u ^^ a)
  apply congrArg (Nat.testBit Recurrent.ring)
  apply congrArg Int.toNat
  omega

theorem period (d m t : Nat) (a : Bool) (l : 17≤m) (j : Nat) (r : j≤d) :
    near (m+12238*(2^d*t)) a j=near m a j := by
  induction d generalizing m t j with
  | zero => rw [show j=0 by omega];exact base _ _ _ l
  | succ d ih =>
    let s := 2^d*t
    let u := 12238*s
    have z : 12238*(2^(d+1)*t)=u+u := by
      unfold u s
      rw [Nat.pow_succ,Nat.mul_assoc (2^d),Nat.two_mul,Nat.mul_add,Nat.mul_add]
    rw [z,←Nat.add_assoc]
    by_cases w : j≤d
    · exact (ih (m+u) t (by omega) _ w).trans (ih m t l _ w)
    have delta (k : Nat) : (near (m+u) a j ^^ near m a j)=
        (near (m+k+u) a j ^^ near (m+k) a j) := by
      induction k with
      | zero => rfl
      | succ k g =>
        rw [g]
        exact shift (m+k) s _ a (by omega) (fun i e => ih _ t (by omega) i (by omega))
    exact (show ∀b c e : Bool,(c ^^ b)=(e ^^ c) → e=b by decide)
      _ _ _ (delta u)

theorem recurrence (i : Nat) (a : Bool) (d : Nat) (e : d<4) :
    near (5*index (i+1)) a d=near 290 a d := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := period 3 290 (5*13^i) a (by decide) d (by omega)
    rw [index,show 5*(58+97904*13^i)=290+12238*(2^3*(5*13^i)) by omega]
    exact h

end Rule30.TrackAcre
