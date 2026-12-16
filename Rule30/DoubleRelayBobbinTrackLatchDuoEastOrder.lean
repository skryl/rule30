import Rule30.DoubleRelayBobbinTrackLatchDuoEast

/-! Retry geometry for the literal Duo source. At one command the
copies progress east on consecutive returns of a common ray clock.
Across commands a later site already exceeds the earlier date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (P v : Word) {i j r s k : Nat}

def offset (i : Nat) := (gate P v).e.distance ((gate P v).i+(3*i+1))

theorem tap (i : Nat) :
    (gate P v).tap (3*i+1) = -(offset P v i:Int) := by
  change 0-(offset P v i:Int)=_
  omega

theorem radius (i : Nat) :
    3*i+5<offset P v i ∧ offset P v i<4*stepSize P v i := by
  obtain ⟨a,b⟩ := (gate P v).e.bounds ((gate P v).i+(3*i+1))
  change 4+(3*i+1)<offset P v i at a
  change offset P v i<2*((gate P v).e.period*2^((gate P v).i+(3*i+1))) at b
  rw [Nat.pow_add,Nat.pow_succ,←Nat.mul_assoc (gate P v).e.period,←Nat.mul_assoc _ _ 2] at b
  change offset P v i<2*(stepSize P v i*2) at b
  omega

theorem behind (i k : Nat) : site P v i k<date P v i k := by
  have := radius P v i
  rw [site,tap]
  omega

theorem ahead (i k : Nat) :
    (tick P v i:Int)+↑((28*k-4)*stepSize P v i) < site P v i k ∨ k=0 := by
  have := radius P v i
  rw [site,tap,date,delay,Nat.mul_right_comm 28,Nat.sub_mul]
  by_cases b : k=0
  · exact Or.inr b
  have := Nat.mul_le_mul_right (stepSize P v i) (show 4≤28*k by omega)
  omega

theorem position (i : Nat) (u : 0<k) : 0<site P v i k := by
  have := ahead P v i k
  omega

theorem within (i : Nat) (l : r<s) :
    site P v i r<site P v i s ∧ date P v i r<date P v i s := by
  have p := radius P v i
  have y := Nat.mul_lt_mul_of_pos_left l (by omega : 0<28*stepSize P v i)
  simp only [site,date,delay]
  omega

theorem growth (a : i<j) : 8*stepSize P v i≤stepSize P v j := by
  rw [stepSize,stepSize,Nat.mul_left_comm 8]
  apply Nat.mul_le_mul_left
  rw [show 8=2^3 from rfl,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {P v} {H : Prop}

theorem rising (h : Emitter P v H) (a : i<j) : tick P v i<tick P v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have q : tick P v j<tick P v (j+1) := TrackOrigin.rises (live h) _
    rcases Nat.lt_or_eq_of_le (by omega : i≤j) with x|rfl
    · exact Nat.lt_trans (ih x) q
    exact q

theorem separated (h : Emitter P v H) (a : i<j) (l : r+2≤8*s) :
    (date P v i r:Int)<site P v j s := by
  have t := rising h a
  have u := ahead P v j s
  have b := Nat.mul_le_mul_left (28*s-4) (growth P v a)
  rw [←Nat.mul_assoc] at b
  have c := Nat.mul_le_mul_right (stepSize P v i) (show 28*r≤(28*s-4)*8 by omega)
  rw [date,delay,Nat.mul_right_comm 28]
  omega

theorem separation (h : Emitter P v H) (a : i<j) (u : 0<r) (l : r≤2*s) :
    (date P v i r:Int)<site P v j s := separated h a (by omega)

theorem moving (h : Emitter P v H) (a : i<j) (u : 0<r) (l : r≤2*s) :
    site P v i r<site P v j s ∧ date P v i r<date P v j s := by
  have := behind P v i r
  have := behind P v j s
  have := separation h a u l
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East
