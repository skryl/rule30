import Rule30.TrackNeedleEdge

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

def epoch (u : Word) := Queue.launch 0 u
def base (u : Word) := 3*u.length-1
def anchor (u : Word) := TrackBeacon.clock.tap (base u)
def encode (u : Word) : Row := fun i => TrackBeacon.clock.row (epoch u) (i+anchor u)
def reading (u : Word) (t : Nat) := index (epoch u+t)-anchor u

def Stream (x : Row) (p : Nat → Int) := ∀t,Edge (Ruler.frame x t) (p t)

theorem shifted (x : Row) (a : Int) (t : Nat) (j : Int) :
    run (fun i => x (i+a)) t j=run x t (j+a) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem scene (u : Word) (t : Nat) (i : Int) :
    Ruler.frame (encode u) t i=TrackBeacon.clock.row (epoch u+t) (i+anchor u) := by
  rw [TrackBeacon.clock.add,show TrackBeacon.clock.P=1 by rfl,Nat.one_mul,Ruler.frame,
    Ruler.frame]
  unfold encode;rw [shifted,Int.add_right_comm]

theorem installed (u : Word) : Stream (encode u) (reading u) := by
  intro t
  have e : 0<epoch u+t := Nat.lt_of_lt_of_le (Queue.range 0 u).1 (Nat.le_add_right _ _)
  have g := atIndex _ e
  have f (i : Int) (h : 0≤i) : TrackBeacon.clock.row (epoch u+t) i=TrackBeacon.pair i :=
    TrackBeacon.clock.fixed _ _ h
  refine ⟨-anchor u,?_,?_,?_,?_⟩
  · rw [scene,f _ (by omega),show -anchor u+anchor u=0 by omega];rfl
  · intro i h
    rw [scene,f _ (by omega)]
    exact decide_eq_false (by omega)
  · dsimp only
    rw [scene,reading,Int.sub_add_cancel,Int.sub_neg,Int.sub_add_cancel]
    exact g.1
  intro i h
  dsimp only
  rw [scene,Int.sub_neg]
  exact g.2 _ (by unfold reading at h;omega)

theorem identifiable (u : Word) {p : Nat → Int} (s : Stream (encode u) p) : p=reading u :=
  funext fun t => unique (s t) (installed u t)

theorem blank (u : Word) (i : Int) (h : i< -1-2*↑(epoch u)-anchor u ∨ -anchor u<i) :
    encode u i=false := by
  rw [encode]
  rcases h with l|l
  · rw [Queue.Fast.Clock.row,show TrackBeacon.clock.P=1 by rfl,Nat.one_mul,Ruler.frame]
    exact (TrackBeacon.edge _).2 _ (by omega)
  rw [TrackBeacon.clock.fixed _ _ (show TrackBeacon.clock.d≤i+anchor u by
    change 0≤_;omega)]
  exact decide_eq_false (by omega)

end Rule30.TrackNeedle
