import Rule30.DoubleTapeProbeTwinTransfer

/-! The transfer needs no prescribed history in the long western
gap. It suffices to retain the three-tap interface, the incoming
marker and the geometric edge. The gap can hold a finite program. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def limit (b a : Nat) := west a-(b:Int)
def trim (b a : Nat) (x : Row) : Row := fun j =>
  if j≤limit b a then decide (j=limit b a) else x j
def gap (b a n : Nat) (y : Row) := trim b a (Seven.make (6*a) (48*n) y)

structure Distances (x : Row) (b a n : Nat) : Prop where
  reg : Register x a n
  edge : Center.Edge x (limit b a)

variable {x y : Row} {a b n i m : Nat}

theorem Register.truncate (h : Register x a n) (b : Nat) :
    Distances (trim b a x) b a n := by
  have q : limit b a< -17 := by unfold limit west;omega
  refine ⟨Seven.Ready.same h (fun j lo => if_neg (by omega)),?_,?_⟩
  · rw [trim,if_pos (Int.le_refl _),decide_eq_true rfl]
  intro j hi
  rw [trim,if_pos (by omega),decide_eq_false (by omega)]

theorem gap.ready (b a n : Nat) (y : Row) : Distances (gap b a n y) b a n :=
  Register.truncate (Seven.make.ready (6*a) (48*n) y) b

theorem gap.free (b a n : Nat) (y : Row) (j : Int) (lo : limit b a<j) (hi : j< -17) :
    gap b a n y j=y j := by
  rw [gap,trim,if_neg (by omega),Seven.make,install,if_neg (by rw [tap.concrete.2.2];omega)]

theorem Twin.distances (h : Twin x a n) : Distances x 0 a n :=
  ⟨h.register,by simpa only [limit,Int.natCast_zero,Int.sub_zero] using h.shape.1⟩

theorem Distances.shape (h : Distances x b a n) :
    Center.Edge x (limit b a) ∧
    (∀ j, 11≤j → j<east n → x j=stock 0 (j-16)) ∧
    x (east n)≠stock 0 (east n-16) := by
  rw [show east n=index (48*n) by unfold east index;omega]
  exact ⟨h.edge,boundary h.reg.1⟩

theorem Distances.advance (h : Distances x b a n) (le : i≤n) :
    Distances (frame x (ticks i)) b (a+i) (n-i) := by
  have t := h.edge.after (ticks i)
  have q : limit b (a+i)+↑(ticks i)=limit b a-↑(ticks i) := by unfold limit west ticks;omega
  refine ⟨h.reg.advance le,?_,?_⟩
  · rw [frame,q,t.1]
  intro j hi
  exact t.2 _ (by omega)

theorem Distances.transfer (h : Distances x b a (n+1)) :
    Output x (n+1) ∧ Kept x ∧ Distances (frame x 3102720) b (a+1) n :=
  ⟨h.reg.output,h.reg.kept,h.advance (i:=1) (by omega)⟩

theorem Register.shorten (h : Register x a n) (lt : m<n) :
    Register (flip x (east m)) a m := by
  rw [show east m=index (48*m) by unfold east index;omega]
  refine ⟨Counter.shorten h.1 (by omega),?_⟩
  intro j hj
  rw [flip,if_neg (by unfold index;omega)]
  exact h.2 _ hj

theorem Distances.shorten (h : Distances x b a n) (lt : m<n) :
    Distances (flip x (east m)) b a m := by
  have le : limit b a<east m := by unfold limit west east;omega
  refine ⟨h.reg.shorten lt,?_,?_⟩
  · rw [flip,if_neg (by omega),h.edge.1]
  intro j hi
  rw [flip,if_neg (by omega),h.edge.2 j hi]

/-- An edge moving west at light speed cannot be made to
represent a smaller number by any causal change of origin. -/
theorem Distances.monotone (h : Distances x b a n) {d : Int} {t r : Nat}
    (causal : -(t:Int)≤d)
    (g : Distances (fun j => run x t (j+d)) b r m) : a≤r := by
  have q := h.edge.after t
  have same : limit b a-↑t=limit b r+d := by
    rcases Int.lt_trichotomy (limit b a-↑t) (limit b r+d) with p|p|p
    · have e := g.edge.2 (limit b a-↑t-d) (by omega)
      dsimp only at e
      rw [Int.sub_add_cancel,q.1] at e
      contradiction
    · exact p
    have e := g.edge.1
    dsimp only at e
    rw [q.2 _ p] at e
    contradiction
  unfold limit west at same
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
