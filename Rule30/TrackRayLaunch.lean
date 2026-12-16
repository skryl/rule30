import Rule30.TrackRayDistance

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def tip (u : Word) (t : Nat) : Int := ↑t-anchor u
def length (u : Word) (t : Nat) := depth (level (epoch u+t))
def Tip (x : Row) (p : Int) := x p=true ∧ ∀i,p<i → x i=false

variable (u : Word) (t : Nat)

theorem frame (i : Int) :
    run (encode u) t i=TrackBeacon.clock.row (epoch u+t) (i-tip u t) := by
  have z := scene u t (i-↑t)
  rw [Ruler.frame,Int.sub_add_cancel] at z
  rw [z,tip]
  congr 1;omega

theorem top : Tip (run (encode u) t) (tip u t) := by
  have f (i : Int) (z : tip u t≤i) :
      run (encode u) t i=TrackBeacon.pair (i-tip u t) := by
    rw [frame,TrackBeacon.clock.fixed _ _ (by change 0≤_;omega)]
    rfl
  refine ⟨?_,fun i l => (f _ (by omega)).trans (decide_eq_false (by omega))⟩
  rw [f _ (Int.le_refl _),Int.sub_self];rfl

theorem age : 0<epoch u+t := Nat.lt_of_lt_of_le (Queue.range 0 u).1 (Nat.le_add_right _ _)

theorem marked :
    Rightmost (run (encode u) t) (fun i => TrackBeacon.pair (i-tip u t))
      (tip u t-length u t) := by
  have g := atIndex _ (age u t)
  rw [index,tap] at g
  constructor
  · dsimp only
    rw [frame,show tip u t-↑(length u t)-tip u t= -↑(length u t) by omega];exact g.1
  intro i h
  rw [frame]
  exact g.2 _ (by unfold length at h;omega)

theorem denied : Ray (run (encode u) t) (tip u t) (length u t) :=
  path (marked u t) (by unfold length;have := deep (level (epoch u+t));omega)

theorem finish : t+length u t/2≤epoch u+2*t := by
  have := short _ (age u t)
  unfold length;omega

end Rule30.TrackRay
