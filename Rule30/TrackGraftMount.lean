import Rule30.TrackGraftPortal

/-! The last low rail of a half group sits at the western edge of
the finite array. Only cells strictly west of the array are filled.
The alarm is a stationary word in the resulting unshifted orbit. -/
namespace Rule30.TrackGraft
open TrackBrake (clock release depth)
set_option Elab.async false

def mount (d : Nat) (w : Data) (i : Int) : Bool :=
  if i< -↑(endTime d)-16 then frontRow (leadTime d) false (i-endTime d)
  else load (d+1) w (i+↑(endTime d)+16)

def relative (x : Row) (d : Nat) (j : Int) := x (j-↑(endTime d)-16)
def last (d : Nat) := 2^d-1

theorem intact (d : Nat) (w : Data) (j : Int) (l : 0≤j) :
    relative (mount d w) d j=load (d+1) w j := by
  rw [relative,mount,if_neg (by omega),show j-↑(endTime d)-16+↑(endTime d)+16=j by omega]

theorem edge (d : Nat) : place (d+1) (last d) 2=↑(2*endTime d+16) := by
  have e : 5*last d+2=west (d+1) := rfl
  have a : west (d+1)≠0 := by unfold west;omega
  have r : order (d+1) (5*last d+2)=0 := by rw [e,order,if_neg a,if_pos rfl]
  rw [place,r,Nat.mul_zero,Int.natCast_zero,Int.zero_add];rfl

theorem duration (d : Nat) : width (d+1) (last d)=d+1 := by
  have a (m : Nat) : depth (m+1) (2^m)=m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ',depth,if_pos (by omega),show 2*2^m/2=2^m by omega,ih]
  rw [width,last,Nat.sub_add_cancel (Nat.two_pow_pos d),a]

variable {d : Nat} {w : Data} {p : Pair}

theorem installed (e : w[last d]?=some p) : Portal (mount d w) d (!p.2) := by
  intro j l
  rw [mount,show ↑(endTime d)+j-↑(endTime d)=j by omega]
  split
  · rename_i h
    rw [frontRow,frontRow,if_pos (show j<0 by omega),if_pos (show j<0 by omega)]
  rename_i h
  have m := cell (d:=d+1) e (by decide : 2<5) j (by change -2*↑(endTime d)-16≤j;omega)
    (by omega)
  rw [edge,line,duration] at m
  rw [show ↑(endTime d)+j+↑(endTime d)+16=↑(2*endTime d+16:Nat)+j by omega,m]
  change TrackBrake.lane (!p.2) (leadTime d) j=_
  by_cases a : j<0
  · rw [TrackBrake.lane,frontRow,if_pos a,if_pos a,preparation _ _ (by rw [spacing] at h;omega)]
  rw [TrackBrake.simple _ _ _ (by omega),front_east _ _ _ (by omega)]

theorem raw_alarm (e : w[last d]?=some p) (t : Nat) :
    alarm.fires (run (mount d w) t) ↔ t=endTime d ∧ p.2=false := by
  rw [(installed e).criterion,Bool.not_eq_true']

theorem actual_contact (e : w[last d]?=some p) (l : p.2=false) :
    let x := mount d w
    let t := leadTime d
    let z := place (d+1) (last d) 2-↑(endTime d)-16
    z+3-↑t=87 ∧ run x t 87=true ∧ alarm.fires (run x (endTime d)) ∧
    ¬alarm.fires (run (flip (run x t) 87) 84) := by
  have h := installed e
  rw [l,Bool.not_false] at h
  refine ⟨?_,h.causal⟩
  rw [edge,spacing]
  omega

end Rule30.TrackGraft
