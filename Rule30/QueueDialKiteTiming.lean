import Rule30.QueueDialKiteTransit

/-! The elapsed startup and command times cover every lower rank.
The largest required power is eight front widths, on a low bit.
The initial part of the scan is essential for early low commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

theorem elapsed (p : CTS.Program) (w : Word) (n t r : Nat) (g : Pin.here p w n t r) :
    3*2^(3*n)+1≤t := by
  induction n generalizing t r with
  | zero =>
    obtain ⟨rfl,_⟩ := g
    decide
  | succ n ih =>
    obtain ⟨s,a,b,d,h,_,⟨u,k,y,_,rfl⟩,rfl⟩ := g
    have := ih s a h
    have z := (Gauge.measured ..).mp y
    rw [Nat.mul_succ,Nat.pow_add _ _ 3,show 2^3=8 from rfl]
    cases b <;> simp [Pin.price] at z <;> omega

theorem small (w : Word) (n : Nat) (h : half w<2^(3*n)) : body w<2^(3*n) := by
  apply (Pin.width w n).mpr
  by_cases g : w=[]
  · simp [g]
  have := Beacon.doubles w g
  have := even w
  apply Nat.le_of_not_gt
  intro k
  have a : 2^(3*n+3)≤2^(3*w.length) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add _ _ 3,show 2^3=8 from rfl] at a;omega

theorem coverage (w : Word) (n t : Nat) (v : Word) (g : 3*2^(3*n)+1≤t)
    (f : body w+t=Pin.focus (3*n) (false::v)) :
    4*2^(3*n)≤half w+t := by
  by_cases h : half w<2^(3*n)
  · have b := small w n h
    have l : 2^(3*n)*8≤body w+t := by
      rw [f,Pin.focus,body]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem enough {j t : Nat} (g : 2^j≤t) : ∀i<j+1,2^i≤t :=
  fun i h => Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) g

theorem decode (w : Word) (n t : Nat) (v : Word) (g : 3*2^(3*n)+1≤t)
    (f : body w+t=Pin.focus (3*n) v) :
    packet (line w) (Beacon.delay w) t=
      some (match v with | [] => 2 | true::_ => 1 | false::_ => 0) := by
  let j := 3*n
  cases v with
  | nil =>
    have y : body w+t=2^(j+2)*(2*0+1) := by
      rw [f,Pin.focus,body,Nat.pow_add _ j 2];simp [j]
    have z : 2^(j+1)≤half w+t := by rw [Nat.pow_succ];unfold j;omega
    have a : 2^(j+2)≤3*t := by rw [Nat.pow_add _ j 2,show 2^2=4 from rfl];unfold j;omega
    rw [contact w _ _ _ y (enough z) a]
    exact congrArg some (show (j+2)%3=2 by unfold j;omega)
  | cons b v =>
    have u := twice v
    cases b
    · have y : body w+t=2^(j+3)*(2*(body v/2)+1) := by
        rw [f,Pin.focus,body,Nat.pow_add _ j 3,Nat.mul_assoc]
        change 2^j*_=2^j*_
        congr 1;simp <;> omega
      have z : 2^(j+2)≤half w+t := by
        rw [Nat.pow_add _ j 2,show 2^2=4 from rfl,Nat.mul_comm]
        exact coverage w n t v g f
      have a : 2^(j+3)≤3*t := by rw [Nat.pow_add _ j 3,show 2^3=8 from rfl];unfold j;omega
      rw [contact w _ _ _ y (enough z) a]
      exact congrArg some (show (j+3)%3=0 by unfold j;omega)
    have y : body w+t=2^(j+1)*(2*(2+2*body v)+1) := by
      rw [f,Pin.focus,body,Nat.pow_succ,Nat.mul_assoc]
      change 2^j*_=2^j*_
      congr 1;simp <;> omega
    have z : 2^j≤half w+t := by unfold j;omega
    have a : 2^(j+1)≤3*t := by rw [Nat.pow_succ];unfold j;omega
    rw [contact w _ _ _ y (enough z) a]
    exact congrArg some (show (j+1)%3=1 by unfold j;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
