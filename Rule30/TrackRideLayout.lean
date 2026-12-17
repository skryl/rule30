import Rule30.TrackRideContinuity

/-! The last retained source position has its own lane. Its former
array position is filled with a fixed zero. The other letters use
the same two-site literal input as the halving array. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (place load pitch stop)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def index (d : Nat) := 2^(d+1)
def letter (w : Word) (i : Nat) := w[i]?.getD false
def east (d : Nat) : Int := ↑(pivot d)+37
def mask (d : Nat) (w : Word) := w.set (index d) false
def row (d : Nat) (w : Word) (j : Int) :=
  if j<east d then lane d (letter w (index d)) (j-↑(pivot d))
  else load (d+1) (mask d w) (j-east d)

theorem line (d : Nat) (w : Word) : Line (row d w) d (letter w (index d)) := by
  intro i l
  rw [row,if_pos (by unfold east;omega),show ↑(pivot d)+i-↑(pivot d)=i by omega]

def whereAt (d i r : Nat) := east d+place (d+1) i r

variable {d i r k : Nat} {w : Word} {a : Bool}

theorem region (e : w[i]?=some a) (v : i≠index d) (q : r<12) :
    TrackBrake.Zone (row d w) (whereAt d i r) (stop (d+1))
      (TrackBrake.raw a r) (TrackBrake.depth (d+1+1) i) := by
  have m : (mask d w)[i]?=some a := by
    rw [mask,List.getElem?_set_ne (by omega),e]
  intro j s t
  rw [row,if_neg (by unfold whereAt place;omega),
    show whereAt d i r+j-east d=place (d+1) i r+j by unfold whereAt;omega]
  exact TrackBrake.slot m q _ s t

theorem regular_input (e : w[i]?=some a) (v : i≠index d) (q : r<12) :
    row d w (whereAt d i r)=TrackBrake.raw a r := by
  have p := region e v q 0 (by omega) (by decide)
  simpa [TrackBrake.lane] using p

theorem masked (d : Nat) (v w : Word) (l : v.length=w.length) (i : Nat) :
    (mask d v)[i]?≠(mask d w)[i]? ↔ i≠index d ∧ v[i]?≠w[i]? := by
  by_cases a : i=index d
  · subst i
    simp [mask,List.getElem?_set,l]
  rw [mask,mask,List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
  simp [a]

theorem low_site (d : Nat) (b : Bool) (i : Int) :
    lane d b i=if i=0 then b else if i=2 then !b else lane d false i := by
  by_cases q : i<0
  · simp [lane,q,show i≠0 by omega,show i≠2 by omega]
  simp only [lane,if_neg q,TrackBrake.digit,if_pos (show 0≤i by omega)]
  cases b <;> simp only [initial,if_false,if_true,Bool.false_eq_true,Bool.not_true,Bool.not_false,
    show (1:Nat)=2^0 by decide,show (4:Nat)=2^2 by decide,Nat.testBit_two_pow,
    show 0=i.toNat ↔ i=0 by omega,show 2=i.toNat ↔ i=2 by omega] <;>
    split <;> simp_all

theorem input_changes (d : Nat) (v w : Word) (l : v.length=w.length) (j : Int) :
    let i := (j-east d).toNat/pitch (d+1)
    row d v j ≠ row d w j ↔
      if j<east d then
        (j=↑(pivot d) ∨ j=↑(pivot d)+2) ∧ letter v (index d)≠letter w (index d)
      else i/12<w.length ∧ (j-east d).toNat%pitch (d+1)=2*stop (d+1)+16 ∧
        (i%12=2 ∨ i%12=3) ∧ i/12≠index d ∧ v[i/12]?≠w[i/12]? := by
  dsimp only
  rw [row,row]
  split
  · rw [low_site d (letter v _),low_site d (letter w _)]
    by_cases t : j=↑(pivot d)
    · subst j;simp
    by_cases u : j=↑(pivot d)+2
    · rw [show j-↑(pivot d)=2 by omega];simp [u]
    simp [t,u,show j-↑(pivot d)≠0 by omega,show j-↑(pivot d)≠2 by omega]
  rename_i h
  have r := TrackBrake.layout (d+1) (mask d v) (mask d w) (by simp [mask,l]) (j-east d)
  dsimp only at r
  rw [r,masked d v w l]
  simp only [mask,List.length_set,show 0≤j-east d by omega,true_and]

end Rule30.TrackRide
