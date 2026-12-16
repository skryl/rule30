import Rule30.PentaLogicData
import Rule30.CompassQueueFast
import Rule30.FlareTidepoolCone
import Rule30.FlareTidepoolMovie

/-! Interpret every packed bit as a site of the correct Rule 30
trajectory, including the eight ticks immediately after an edit. -/
namespace Rule30.Penta.Logic
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Pool)
namespace Channel
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (drive neighborhood reset)
set_option Elab.async false
variable {x : Row} {v t n k : Nat} {a : Bool}

def pulse (a : Bool) (v : Nat) := if a then high v else low v
def flow (t v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => pulse (drive (t+n)) (flow t v n)

theorem tick (h : Top x 6 v) (e : x 5=a) : Top (step x) 6 (pulse a v) := by
  have p : pulse a v=((v <<< 1) ||| a.toNat) ^^^ (v ||| v >>> 1) := by
    cases a
    · simp [pulse,low]
    rfl
  intro i
  rw [step,localRule,p,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftRight,h,
    show 6+↑i+1=(6:Int)+↑(1+i:Nat) by omega,h]
  cases i with
  | zero =>
    rw [show (6:Int)+↑(0:Nat)-1=5 by decide,e]
    cases a <;> rfl
  | succ i =>
    rw [show (6:Int)+↑(i+1:Nat)-1=6+↑i by omega,h]
    have z : a.toNat<2^(i+1) := by
      have : 2^1≤2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
      cases a <;> simp <;> omega
    rw [Nat.testBit_lt_two_pow z,Bool.or_false,decide_eq_true (by omega : i+1≥1)]
    simp

theorem simulate (h : Top x 6 v) (b : ∀j<n,run x j 5=drive (t+j)) :
    Top (run x n) 6 (flow t v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run,flow]
    exact tick (ih (fun i l => b i (by omega))) (b n (by omega))

theorem full (h : Pool x) (f : Top x 6 v) (n : Nat) :
    Top (run x n) 6 (flow 0 v n) :=
  simulate f (fun i _ => by rw [Nat.zero_add,neighborhood h])

theorem cycle (h : Pool x) (f : Top x 6 v) (k : Nat) :
    Top (run x (11*k)) 6 (blocks v k) := by
  induction k with
  | zero => exact f
  | succ k ih =>
    rw [Nat.mul_succ,run_add,blocks]
    exact full (reset h _ (by omega : (11*k)%11=0)) ih 11

theorem part (h : Pool x) (f : Top x 6 v) (k n : Nat) :
    Top (run x (11*k+n)) 6 (flow 0 (blocks v k) n) := by
  rw [run_add]
  exact full (reset h (11*k) (by omega)) (cycle h f k) n

end Channel
end Rule30.Penta.Logic
