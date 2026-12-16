import Rule30.MovingReelThreadPairLoop

/-!
Changing an emitted bit once changes every later input on that
lane, leaving the other lane alone. Two consecutive outputs can
be used again after an arbitrarily long affine delay. These are
the same two values at all visits.
-/
namespace Rule30.MovingReel.ThreadPair
open ForwardLoom.Braid (view view_run)

def pin (z : Row) (u : Nat) := run z (39*u) (position u-1)
def tap (z : Row) (u : Nat) := run z (39*u+8) (position u-1)

def trial (z : Row) (u : Nat) : Row := fun j=>
  let x := run z (39*u+8)
  if j=position u-1 then !(x j) else x j

def received (z : Row) (u v : Nat) := run (trial z u) (39*(v-u)-8) (position v-1)

theorem align (z : Row) (u : Nat) :
    move (block z u) true=view (run (trial z u) 31) (position (u+1)) := by
  have h : reverse (run (block z u) 8)=view (trial z u) (position u) := by
    funext j
    rw [block,view_run]
    simp only [reverse,view,trial,←run_add,show position u+j=position u-1 ↔ j= -1 by omega]
  funext j
  rw [move,if_pos rfl,h,view_run,view,view,view]
  congr 1;unfold position;omega

variable {z : Row} {a b : Bool} {u v : Nat}

theorem Ready.perturb (h : Ready z a b) (l : u<v) :
    received z u v=if u%2=v%2 then !(value a b v) else value a b v := by
  have f := (h.recur u).send true
  rw [align,Bool.xor_true] at f
  have g := (f.ports (v-u-1)).1
  rw [view_run,view,←run_add,show 31+39*(v-u-1)=39*(v-u)-8 by omega,
    show position (u+1)+(position (v-u-1)-1)=position v-1 by unfold position;omega] at g
  rw [received,g]
  unfold value
  repeat' first | rfl | omega | split

def target (s j i : Nat) := s+3*j+i

theorem Ready.both (h : Ready z a b) (s j i : Nat) (l : 0<s) (c d : Bool) :
    let y := move (move (block z (2*j)) c) d
    let n := 2*(target s j i-j-1)
    pin y n=(a ^^ c) ∧ pin y (n+1)=(b ^^ d) ∧
      2*j+2+n=2*target s j i := by
  have f := h.recur (2*j)
  rw [value,if_pos (by omega),value,if_neg (by omega)] at f
  let n := 2*(target s j i-j-1)
  have g := f.two c d
  refine ⟨?_,?_,by unfold target;omega⟩
  · have x := (g.ports n).1
    rw [value,if_pos (by unfold n;omega)] at x
    exact x
  have x := (g.ports (n+1)).1
  rw [value,if_neg (by unfold n;omega)] at x
  exact x

theorem affine (a b : Bool) (s j i : Nat) (l : 0<s) :
    let z := start a b
    let u := 2*j
    let v := 2*target s j i
    tap z u=a ∧ tap z (u+1)=b ∧
    pin z v=tap z u ∧ pin z (v+1)=tap z (u+1) ∧
    received z u v=(!a) ∧ received z u (v+1)=b ∧
    received z (u+1) v=a ∧ received z (u+1) (v+1)=(!b) := by
  let z := start a b
  let u := 2*j
  let v := 2*target s j i
  have k : u+1<v := by unfold u v target;omega
  have h := startRow a b
  have e : u%2=0 := by unfold u;omega
  have f : v%2=0 := by unfold v;omega
  change tap z u=a ∧ tap z (u+1)=b ∧
    pin z v=tap z u ∧ pin z (v+1)=tap z (u+1) ∧
    received z u v=(!a) ∧ received z u (v+1)=b ∧
    received z (u+1) v=a ∧ received z (u+1) (v+1)=(!b)
  unfold z pin tap
  rw [(h.ports u).2.2,(h.ports (u+1)).2.2,(h.ports v).1,(h.ports (v+1)).1,
    h.perturb (by omega),h.perturb (by omega),h.perturb (by omega),h.perturb (by omega)]
  simp [value,e,f,show (u+1)%2=1 by omega,show (v+1)%2=1 by omega]

end Rule30.MovingReel.ThreadPair
