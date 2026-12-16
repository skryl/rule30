import Rule30.TrackStripeTrigger

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def clockOf (u : Word) : Queue.Fast.Clock where
  x := input u
  d := edge u
  P := 2
  E := 0
  B := fun j => 4*2^j
  H := by
    intro i z;exact cycle u i (by omega)
  L := by
    intro j
    have := Nat.two_pow_pos j
    rw [Ruler.frame,
      show edge u-↑(4*2^j:Nat)+↑(2*2^j:Nat)=edge u-↑(2*2^j:Nat) by omega,
      (left u _).1,blank u _ (.inl (by omega))]
    decide

def depth (u : Word) : Nat → Nat
  | 0 => 0
  | j+1 => (clockOf u).distance j

theorem tap (u : Word) (j : Nat) :
    (clockOf u).tap j=edge u-↑(depth u (j+1)) := rfl

theorem ruler (u : Word) (t : Nat) (l : 0<t) :
    Rightmost (Ruler.frame (input u) (2*t)) (input u) (edge u-↑(depth u (level t+1))) := by
  let q := clockOf u
  obtain ⟨m,z⟩ := TrackNeedle.odd t l
  have a := q.stride 0 (level t) (2*m+1)
  rw [Nat.zero_add,←z,q.zero,decide_eq_true (by omega),Bool.xor_true] at a
  have f : q.row t=Ruler.frame (input u) (2*t) := rfl
  rw [←f,←tap]
  constructor
  · change q.row t (q.tap (level t))≠q.x (q.tap (level t))
    rw [a];cases q.x (q.tap (level t)) <;> decide
  intro i g
  have x := q.periodic 0 (level t) (2*m+1) i g
  rw [Nat.zero_add,←z,q.zero] at x
  exact x

theorem far (u : Word) (j : Nat) : 3≤depth u (j+1) := by
  apply Nat.le_of_not_gt
  intro z
  have y := ruler u (2^j) (Nat.two_pow_pos _)
  rw [TrackSeed.levelAt] at y
  have f := frame u (2*2^j) (edge u-↑(depth u (j+1))) (by omega)
  rw [phaseBit,if_neg (by omega)] at f
  exact y.1 f

theorem growing (u : Word) {i j : Nat} (l : i<j) : depth u i<depth u j := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => have := far u j;rw [depth];omega
    | succ i =>
      have x := (clockOf u).decreasing (show i<j by omega)
      rw [tap,tap] at x;omega

theorem near (u : Word) (j : Nat) : depth u (j+1)≤4*2^j :=
  (Odometer.first_spec ((clockOf u).delta j) ((clockOf u).B j)).1

end Rule30.TrackStripe
