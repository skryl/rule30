import Rule30.PentaPitchWireLoad

/-! Re-embed the first 105D steps of the reflected line as their own
round trip. Three existing wire cells now share site zero. The two
outgoing contacts there have exactly the desired separation. -/
namespace Rule30.Penta.Pitch.Wire.Train.Coil
set_option Elab.async false

def gap (D : Nat) : Int := ↑(105*D:Nat)
def top (D N : Nat) : Int := ↑(delay D N)-1
def lower (D N : Nat) := top D N-gap D

def place (D N : Nat) (n : Int) : Int :=
  if lower D N<n then min (top D N-n) (n-lower D N)
  else min (lower D N-n) (n-1)

def arm (D N : Nat) (n : Int) :=
  if lower D N<n then decide (top D N-n≤n-lower D N)
  else decide (lower D N-n≤n-1)
def label (D N : Nat) (n : Int) := (decide (lower D N<n),arm D N n)

theorem capacity {D N : Nat} {n m : Int}
    (s : place D N n=place D N m) (a : label D N n=label D N m) : n=m := by
  have v : (lower D N<n)=(lower D N<m) := by
    have e := congrArg Prod.fst a
    simp only [label,decide_eq_decide] at e
    exact propext e
  have e : arm D N n=arm D N m := congrArg Prod.snd a
  unfold arm at e
  unfold place at s
  by_cases b : lower D N<n
  · rw [if_pos b,if_pos (v ▸ b)] at e s
    simp only [decide_eq_decide] at e;omega
  rw [if_neg b,if_neg (v ▸ b)] at e s
  simp only [decide_eq_decide] at e;omega

theorem speed (D N : Nat) (n : Int) (v : 1≤lower D N) (u : 2≤gap D) :
    place D N n-1≤place D N (n-1) ∧ place D N (n-1)≤place D N n+1 := by
  unfold place lower at *
  split <;> split <;> omega

variable {D N : Nat} (d : 3≤D) (h : 6≤N)
include d h

theorem room : 1≤lower D N ∧ 2≤gap D := by
  have e := Nat.mul_le_mul_left D h
  unfold lower top gap delay
  omega

theorem origin : place D N (top D N)=0 ∧ place D N (lower D N)=0 ∧ lower D N<top D N := by
  have := room d h
  unfold place lower at *
  split <;> split <;> omega

theorem pinAt (m : Nat) : place D N (contact m)=pin m := by
  have := room d h
  unfold place contact pin
  split <;> omega

theorem unit (n : Int) : place D N n-1≤place D N (n-1) ∧
    place D N (n-1)≤place D N n+1 :=
  speed _ _ _ (room d h).1 (room d h).2

end Rule30.Penta.Pitch.Wire.Train.Coil
