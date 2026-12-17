import Rule30.TrackRideBranch

/-! The common physical clock and a data-independent observation
map. These are used only to assert the generation invariant. The
actual report is the simultaneous raw word at the fixed site. -/
namespace Rule30.TrackRide
open DoubleRelay.Bobbin
open TrackBrake (clock phase trim)
open TrackGraft (code)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000

def boundary (d : Nat) := 2*d+5
def date (d j : Nat) :=
  if j<boundary d then clock j else pivot d+5*(j-boundary d)
def records (x : Row) (d n j : Nat) :=
  let t := date d j
  if j≤2*d+2 then board x d t n (phase j)
  else if j=2*d+3 then returnY x d t
  else if j=2*d+4 then returnX x d t
  else if j=boundary d then firstY x (-3)
  else
    let z := (-3:Int)+↑((j-boundary d)/2:Nat)
    if phase j then pick x z Y else trim (pick x z X)

def snapshot (x : Row) (d n j : Nat) := records (run x (date d j)) d n j

variable {d j : Nat} {w : Word}

theorem strict (d j : Nat) : date d j<date d (j+1) := by
  unfold date pivot boundary clock
  split <;> split <;> omega

theorem before (h : j<boundary d) : date d j=clock j := if_pos h

theorem after (d n : Nat) :
    date d (boundary d+2*n)=pivot d+10*n ∧
    date d (boundary d+2*n+1)=pivot d+10*n+5 := by
  rw [date,if_neg (by omega),date,if_neg (by omega)]
  omega

theorem entry (l : w.length=2^d*3) :
    TrackBrake.thin w (d+1)=pair d w := by
  rw [TrackBrake.next,triple l,Track.thin,Track.thin];rfl

theorem phase0 (l : w.length=2^d*3) (u : j≤2*d+2) :
    snapshot (row d w) d w.length j=(Code.epoch (source w) j).tape := by
  rw [snapshot,records,if_pos u,before (by unfold boundary;omega)]
  by_cases e : j=2*d+2
  · rw [e,show 2*d+2=2*(d+1) by omega,reached (paired l),
      show phase (2*(d+1))=false by simp [phase]]
    have a := array w (k:=d+1) (Nat.le_refl _) false
    simp only [Bool.toNat_false,Nat.add_zero,entry l,Bool.false_eq_true,if_false] at a
    exact a
  have a (k : Nat) (v : k≤d) (y : Bool) :
      board (run (row d w) (clock (2*k+y.toNat))) d (clock (2*k+y.toNat)) w.length y=
      (Code.epoch (source w) (2*k+y.toNat)).tape :=
    (array w (by omega) y).trans (low_epoch l v y).symm
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with p|p
  · rw [p,show phase (2*(j/2))=false by simp [phase]];exact a _ (by omega) false
  rw [p,show phase (2*(j/2)+1)=true by simp [phase]];exact a _ (by omega) true

theorem switched (l : w.length=2^d*3) :
    snapshot (row d w) d w.length (2*d+3)=(Code.epoch (source w) (2*d+3)).tape ∧
    snapshot (row d w) d w.length (2*d+4)=(Code.epoch (source w) (2*d+4)).tape := by
  have a := outputs l
  constructor
  · rw [snapshot,records,if_neg (by omega),if_pos rfl,before (by unfold boundary;omega),a.1,
      show 2*d+3=2*(d+1)+true.toNat by simp;omega,high_epoch (paired l)]
  rw [snapshot,records,if_neg (by omega),if_neg (by omega),if_pos rfl,
    before (by unfold boundary;omega),a.2,
    show 2*d+4=2*(d+2)+false.toNat by simp;omega,high_epoch (result l)]

end Rule30.TrackRide
