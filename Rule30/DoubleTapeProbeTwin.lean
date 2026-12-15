import Rule30.DoubleTapeProbeSevenReturn

/-! Independent geometric inputs. A west edge recedes while an
east marker approaches. The two distances use different spatial
units but each changes by exactly one at the same opening. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
open Stride.Echo (point target)
set_option Elab.async false

variable {x : Row} {a m n i : Nat}

theorem boundary (h : Stored x false n) :
    (∀ j, 11≤j → j<index n → x j=stock 0 (j-16)) ∧
    x (index n)≠stock 0 (index n-16) := by
  have q := Stride.lane.first h.2
  rw [Int.sub_add_cancel,show point (64*n)=index n-16 by unfold point index;omega] at q
  constructor
  · intro j lo hi
    have e := q.1 (j-16) (by omega)
    rwa [high,if_neg (by omega),Int.sub_add_cancel] at e
  have e := q.2
  rwa [high,if_neg (by unfold index;omega),Int.sub_add_cancel] at e

theorem Live.first (h : Live x a n) :
    (∀ j, 11≤j → j<index n → x j=stock 0 (j-16)) ∧
    x (index n)≠stock 0 (index n-16) := boundary h.stored

/-- A single earlier marker suffices. The old marker and all
material beyond it are left exactly as they were. -/
theorem shorten (h : Stored x false n) (lt : m<n) :
    Stored (flip x (index m)) false m := by
  have e (j : Int) (hi : j≤point (64*m)+1) :
      high (flip x (index m)) j=target (64*m) j := by
    rw [high,target.toggle]
    split
    · rw [decide_eq_false (by unfold point;omega),Bool.xor_false]
    rw [flip,(boundary h).1 _ (by omega) (by unfold point at hi;unfold index;omega),Int.add_sub_cancel]
    by_cases z : j=point (64*m)
    · rw [if_pos (by unfold index;unfold point at z;omega),decide_eq_true z,Bool.xor_true]
    rw [if_neg (by unfold index;unfold point at z;omega),decide_eq_false z,Bool.xor_false]
  have t := target.flight (64*m)
  refine ⟨?_,t.1,Stride.head ?_,?_⟩
  · intro j hj
    rw [flip,if_neg (by unfold index;omega)]
    exact h.1 _ hj
  · intro j hj
    exact (e _ (by omega)).trans (t.2.1.1 _ hj)
  · intro j hj
    change j<point (64*m)-3 at hj
    exact (e _ (by omega)).trans (t.2.2 _ hj)

theorem Live.shorten (h : Live x a n) (lt : m<n) :
    Live (flip x (index m)) a m := by
  refine ⟨Counter.shorten h.stored lt,?_⟩
  rw [←h.past]
  funext j
  rw [clearEast,clearEast]
  split
  · exact if_neg (by unfold index;omega)
  rfl

def west (a : Nat) : Int := -904966-6205440*a
def east (n : Nat) : Int := 14+2792448*n
def ticks (i : Nat) := 3102720*i
def startPair (a n : Nat) := load (Seven.phase (6*a)) (48*n)

structure Twin (x : Row) (a n : Nat) : Prop where
  live : Live x (Seven.phase (6*a)) (48*n)

theorem startPair.ready (a n : Nat) : Twin (startPair a n) a n := ⟨load.live ..⟩

theorem Twin.shape (h : Twin x a n) :
    Center.Edge x (west a) ∧
    (∀ j, 11≤j → j<east n → x j=stock 0 (j-16)) ∧
    x (east n)≠stock 0 (east n-16) := by
  rw [show Counter.west a=edge (Seven.phase (6*a)) by
      unfold Counter.west edge Seven.phase duration;omega,
    show Counter.east n=index (48*n) by unfold Counter.east index;omega]
  exact ⟨h.live.edge,h.live.first⟩

theorem Twin.advance (h : Twin x a n) (le : i≤n) :
    Twin (frame x (ticks i)) (a+i) (n-i) := by
  have t := h.live.advance (i:=48*i) (by omega)
  rw [show Seven.phase (6*a)+48*i=Seven.phase (6*(a+i)) by unfold Seven.phase;omega,
    show 48*n-48*i=48*(n-i) by omega,
    show duration (48*i)=ticks i by unfold duration ticks;omega] at t
  exact ⟨t⟩

theorem Twin.step (h : Twin x a (n+1)) :
    Twin (frame x 3102720) (a+1) n := h.advance (i:=1) (by omega)

theorem Twin.shorten (h : Twin x a n) (lt : m<n) :
    Twin (flip x (east m)) a m := by
  rw [show east m=index (48*m) by unfold east index;omega]
  exact ⟨h.live.shorten (by omega)⟩

theorem Twin.samePast (h : Twin x a n) (lt : m<n) (t : Nat) (le : t≤ticks m)
    (j : Int) (hi : j<11) : frame (flip x (east m)) t j=frame x t j := by
  have v := (h.shorten lt).live
  have e : t≤duration (48*m) := by unfold ticks at le;unfold duration;omega
  rw [v.stored.west (Nat.le_refl _) _ e _ hi,h.live.stored.west (by omega) _ e _ hi,
    v.past,h.live.past]

theorem Twin.ready (h : Twin x a n) : Seven.Ready x (6*a) (48*n) :=
  Seven.ofLive h.live

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
