import Rule30.TrackSeedDistinct

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def clockOf (u : Word) : Queue.Fast.Clock where
  x := input u
  d := pad u
  P := 1
  E := 0
  B := fun j => 2*pad u+2*2^j
  H := by
    intro i z
    rw [Ruler.frame,run,run,step,show i+↑(1:Nat)-1=i by omega,
      blank u (i+↑(1:Nat)) (by omega),blank u (i+↑(1:Nat)+1) (by omega)]
    cases input u i <;> rfl
  L := by
    intro j
    have := Nat.two_pow_pos j
    rw [Ruler.frame,Nat.one_mul,
      show (pad u:Int)-↑(2*pad u+2*2^j:Nat)+↑(2^j:Nat)= -(pad u:Int)-↑(2^j:Nat) by omega,
      (left u _).1,blank u _ (by omega)]
    decide

def depth (u : Word) (j : Nat) := (clockOf u).distance j

theorem tap (u : Word) (j : Nat) :
    (clockOf u).tap j=(pad u:Int)-↑(depth u j) := rfl

theorem growing (u : Word) {i j : Nat} (l : i<j) : depth u i<depth u j := by
  have := (clockOf u).decreasing l
  rw [tap,tap] at this;omega

theorem near (u : Word) (j : Nat) : depth u j≤2*pad u+2*2^j :=
  (Odometer.first_spec ((clockOf u).delta j) ((clockOf u).B j)).1

theorem ruler (u : Word) (t : Nat) (l : 0<t) :
    Rightmost (Ruler.frame (input u) t) (input u) ((pad u:Int)-↑(depth u (level t))) := by
  let q := clockOf u
  obtain ⟨m,z⟩ := TrackNeedle.odd t l
  have a := q.stride 0 (level t) (2*m+1)
  rw [Nat.zero_add,←z,q.zero,decide_eq_true (by omega),Bool.xor_true] at a
  have f : q.row t=Ruler.frame (input u) t := by
    rw [Queue.Fast.Clock.row,show q.P=1 by rfl,Nat.one_mul];rfl
  rw [←f,←tap]
  constructor
  · change q.row t (q.tap (level t))≠q.x (q.tap (level t))
    rw [a];cases q.x (q.tap (level t)) <;> decide
  intro i g
  have x := q.periodic 0 (level t) (2*m+1) i g
  rw [Nat.zero_add,←z,q.zero] at x
  exact x

end Rule30.TrackSeed
