import Rule30.DoubleRelayBobbinTrackNineLayout

/-! The second sweep emits both data and timing. No scheduled request earlier than the new generation sees a high. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

def firstDate (e : Word) (m i : Nat) := 160*extent e m+170+64*i
def entry (b : Bool) (e : Word) (m : Nat) :=
  20*width e m + (20*(2*extent e m+3)+64*ones (program b e m))
def initialIndex (e : Word) (m : Nat) := 6*extent e m+m+1
def index (e : Word) (m : Nat) := initialIndex e m+ones e
def firstEmpty (e : Word) (m : Nat) := firstDate e m (index e m)+30

theorem scheduled (h : Layout w b e m) (i : Nat) :
    Stride.date P w i = firstDate e m i := by
  rw [Stride.date,Stride.candidate,h.size,width,show P.length=9 from rfl,firstDate]
  omega

theorem formula (e : Word) (m : Nat) :
    firstEmpty e m=entry false e m+40*(9*extent e m+1) := by
  rw [firstEmpty,firstDate,index,initialIndex,entry,count,width,extent,Bool.toNat_false]
  omega

theorem sweep (h : Layout w b e m) :
    iterateSource CTS.next (boundary P w) (20*width e m)=
      Weave.start (machine P).compile (true,program b e m) := by
  have q := Timing.sweep_cost P w false (by decide)
  rw [h.size,if_neg (by decide),Nat.add_zero] at q
  rw [boundary,←q,Weave.step,Weave.Machine.exactly,halve,h.size,h.select,
    show width e m%2=1 by unfold width;omega]
  rfl

theorem reached (h : Layout w b e m) :
    iterateSource CTS.next (boundary P w) (entry b e m)=boundary P (result b e m) := by
  have q := Timing.sweep_cost P (program b e m) true (by decide)
  rw [size,if_pos rfl,show 8*(P.length-1)=64 from rfl] at q
  rw [entry,Code.plus,sweep h,←q,Weave.step,Weave.Machine.exactly,next]
  rfl

private theorem limit (u : Word) : (ys true u).length%2=0 ∧ (ys true u).length≤76*u.length := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [one,List.length_append,List.length_cons,record,Timing.route _ _ _ (by decide)]
    cases b <;> simp [show P.length=9 from rfl] <;> omega

private theorem silent (h : Layout w b e m)
    (a : 64*extent e m+46≤j) (v : j%2=0) :
    (ys true (program b e m))[j]?≠some true := by
  let u := false::b::controls e
  have p : program b e m=u++full (2*m+1) := rfl
  have c : u.length=2*e.length+2 := by simp [u,controlLength]
  have q := limit u
  have y := h.room
  have l := h.positive
  have z : (ys true u).length≤j := by omega
  rw [p,append,List.getElem?_append_right z]
  exact low (even _ _) (by omega)

theorem before (h : Layout w b e m) (a : Sample d)
    (l : firstDate e m i+d<entry b e m) :
    ¬High (boundary P w) (firstDate e m i+d) := by
  let t := 20*width e m
  let v := 8*(program b e m).length
  let j := firstDate e m i+d-t-v
  have z : t=80*extent e m+100 := by unfold t width;omega
  have y : v=16*extent e m+24 := by unfold v;rw [size];omega
  have g : 64*extent e m+46≤j := by unfold j firstDate;omega
  have k : j%2=0 := by unfold Sample at a;unfold j firstDate;omega
  have q : j<(ys true (program b e m)).length := by
    have r := Timing.sweep_cost P (program b e m) true (by decide)
    rw [Weave.cost,if_pos rfl,show 8*(P.length-1)=64 from rfl] at r
    change v+(ys true (program b e m)).length=20*(program b e m).length+64*ones (program b e m) at r
    rw [size] at r
    rw [entry] at l
    unfold j t at *
    omega
  have f := Weave.middleAt (machine P).compile (true,program b e m)
  rw [High,show firstDate e m i+d=20*width e m+(v+j) by change _=t+(v+j);unfold j at *;omega,
    Code.plus,sweep h,Code.plus]
  dsimp only at f
  rw [show v=8*(program b e m).length from rfl,f,(Timing.cut _ j q).2]
  exact silent h g k

end Rule30.DoubleRelay.Bobbin.Track.Nine
