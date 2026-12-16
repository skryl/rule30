import Rule30.CyclicScanClipCard

/-! Two active contacts followed by any number of idle blocks. Every new pass inverts both live payloads while reusing precisely the same program. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def span (m : Nat) := m+2
def active (m j : Nat) := decide (j%span m<2)
def feed (m : Nat) : Shuttle.Schedule := fun j => card (active m j)

def push (z : Bits) := (z.2,!z.1)
def invert (z : Bits) := (!z.1,!z.2)
def turns (z : Bits) : Nat → Bits
  | 0 => z
  | n+1 => invert (turns z n)
def place (z : Bits) : Nat → Bits
  | 0 => z
  | 1 => push z
  | _+2 => invert z
def state (m : Nat) (z : Bits) (j : Nat) := place (turns z (j/span m)) (j%span m)

theorem positive (m : Nat) : 0<span m := by unfold span;omega

theorem periodic (m : Nat) : Shuttle.Periodic (feed m) 0 (span m) :=
  ⟨positive m,fun _ _ => by rw [feed,feed,active,active,Nat.add_mod_right]⟩

theorem turn (z : Bits) (i : Nat) :
    place z (i+1)=rotate (decide (i<2)) (place z i) := by
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    rw [rotate,if_neg (by simp),place,place]

theorem first (m : Nat) (z : Bits) : state m z 0=z := by
  simp [state,turns,place]

theorem following (m : Nat) (z : Bits) (j : Nat) :
    state m z (j+1)=rotate (active m j) (state m z j) := by
  rw [state,state,active,←turn]
  have l := Nat.mod_lt j (positive m)
  by_cases p : j%span m+1=span m
  · have a : j+1=j/span m*span m+span m := by
      have w := Nat.div_add_mod j (span m)
      rw [Nat.mul_comm] at w
      omega
    rw [a,←Nat.succ_mul,Nat.mul_div_cancel _ (positive m),Nat.mul_mod_left,place,turns,p,span,place]
  have h : j%span m+1<span m := by omega
  have g : j+1=j/span m*span m+(j%span m+1) := by
    have w := Nat.div_add_mod j (span m)
    rw [Nat.mul_comm] at w
    omega
  rw [g,Nat.mul_comm (j/span m) (span m),Nat.mul_add_div (positive m),Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem nextPass (m : Nat) (z : Bits) (j : Nat) :
    state m z (j+span m)=invert (state m z j) := by
  rw [state,state,Nat.add_mod_right,Nat.add_div_right _ (positive m),turns]
  generalize j%span m=i
  match i with
  | 0 | 1 | _+2 => rfl

end Rule30.CyclicScan.Clip
