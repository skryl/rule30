import Rule30.QueueDialPinGate

/-! At the second tap, sampled every two front periods, each pair of bits is followed by its complement. A phase determined only by the rank aligns the recurring pattern to 1100. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def unit (j : Nat) := 2^(j+1)

def eye (j k : Nat) := frame single (unit j*k) (clock.tap (j+2))

theorem flip (j k : Nat) : eye j (k+2)=(!eye j k) := by
  have z := Bool.eq_not_of_ne (clock.front (unit j*k) (j+2)).1
  rw [Clock.row,Clock.row,show clock.P=1 from rfl,Nat.one_mul,Nat.one_mul] at z
  rw [eye,eye,Nat.mul_add,show unit j*2=2^(j+2) from (Nat.pow_succ _ _).symm]
  exact z

theorem period (j k u : Nat) : eye j (k+4*u)=eye j k := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [show k+4*(u+1)=k+4*u+2+2 by omega,flip,flip,Bool.not_not,ih]

theorem start (j : Nat) : eye j 0=false := by
  rw [eye,Nat.mul_zero,Ruler.origin]
  exact (base _).2

def shift (j : Nat) : Nat := if eye j 1 then 1 else 2

theorem four (j : Nat) :
    eye j (shift j)=true ∧ eye j (shift j+1)=true ∧
    eye j (shift j+2)=false ∧ eye j (shift j+3)=false := by
  have h : eye j 2=true := by rw [flip j 0,start];rfl
  have p : eye j 3=(!eye j 1) := flip j 1
  have q : eye j 4=false := by rw [flip j 2,h];rfl
  have r : eye j 5=eye j 1 := by rw [flip j 3,p,Bool.not_not]
  cases e : eye j 1 <;> simp [shift,e,h,p,q,r]

def beginAt (j : Nat) (v : Word) := unit j*(shift j+body v/2)

theorem alert (j : Nat) (v : Word) :
    eye j (shift j+body v/2)=true ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true (four j).1 rfl
  | cons b v =>
    cases b
    · rw [body,Bool.toNat_false,
        show shift j+(4+2*0+8*body v)/2=shift j+2+4*body v by omega,period,(four j).2.2.1]
      simp
    rw [body,Bool.toNat_true,
      show shift j+(4+2*1+8*body v)/2=shift j+3+4*body v by omega,period,(four j).2.2.2]
    simp

theorem head (j : Nat) (b : Bool) (v : Word) :
    eye j (shift j+body (b::v)/2+1)=b := by
  cases b
  · rw [body,Bool.toNat_false,
      show shift j+(4+2*0+8*body v)/2+1=shift j+3+4*body v by omega,period,(four j).2.2.2]
  rw [body,Bool.toNat_true,
    show shift j+(4+2*1+8*body v)/2+1=shift j+4*(body v+1) by omega,period,(four j).1]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Tone
