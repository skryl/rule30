import Rule30.TrackChimeShortBoard

/-! A dyadic advance always differs on one of the last seven
unshielded Flare columns. This supplies clock bounds on the full row. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open TrackUniform (gate)
set_option Elab.async false
set_option maxHeartbeats 2000000

def stepSize (P w : Word) (j : Nat) := (gate P w).P*2^j
def reach (r : Nat) :=
  ((0x12131113111116232221131221111114221323141113213213221132713113222153131311111313111111421213111311311141322113111111311514313132111321321113210:Nat)
    >>> (4*r))%16

theorem residue (P w : Word) (j : Nat) : stepSize P w j%143≠0 := by
  have f (n : Nat) : 2^n%143≠0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  rw [stepSize,TrackUniform.period,TrackTriplet.ticks,←Nat.pow_add,←Nat.pow_add]
  exact f _

set_option maxHeartbeats 6000000 in
theorem witness (r : Fin 143) : 0<r.val →
    1≤reach r.val ∧ reach r.val≤7 ∧
    Flare.bit (18-↑(reach r.val)+39*↑r.val)≠Flare.bit (18-↑(reach r.val)-↑r.val) := by
  decide +revert +kernel

def bound (P w : Word) (j : Nat) :=
  8+stepSize P w j+reach (stepSize P w j%143)

theorem shifted (y : Row) (q r : Nat) (a : 1≤r)
    (e : Flare.bit (18-↑r+39*↑(q%143))≠Flare.bit (18-↑r-↑(q%143))) :
    Ruler.frame (install y) q (8-↑(8+q+r:Nat))≠install y (8-↑(8+q+r:Nat)) := by
  rw [Ruler.frame,west _ _ _ (by omega),install,if_pos (by omega)]
  rw [Flare.same (j:=18-↑r+39*↑(q%143)) (by omega),
    Flare.same (i:=18+(8-↑(8+q+r:Nat))) (j:=18-↑r-↑(q%143)) (by omega)]
  exact e

theorem bounds (q : Nat) (h : q%143≠0) :
    1≤reach (q%143) ∧ reach (q%143)≤7 ∧
    Flare.bit (18-↑(reach (q%143))+39*↑(q%143))≠Flare.bit (18-↑(reach (q%143))-↑(q%143)) :=
  witness ⟨q%143,by omega⟩ (Nat.pos_of_ne_zero h)

theorem shift (P w : Word) (j : Nat) :
    Ruler.frame (row P w) (stepSize P w j) (8-↑(bound P w j))≠
      row P w (8-↑(bound P w j)) := by
  have h := bounds _ (residue P w j)
  exact shifted _ _ _ h.1 h.2.2

def clock (P w : Word) : Clock where
  x := row P w
  d := 8
  P := (gate P w).P
  E := 0
  H := returns P w
  B := bound P w
  L := shift P w

theorem depth (P w : Word) (j : Nat) : (clock P w).tap j+↑j<8 := by
  induction j with
  | zero =>
    have h := ((clock P w).change 0).1
    rw [Clock.row,Nat.pow_zero,Nat.mul_one] at h
    by_cases b : 8≤(clock P w).tap 0
    · exact False.elim (h (returns P w _ b))
    omega
  | succ j ih =>
    have := (clock P w).decrease j
    omega

theorem floor (P w : Word) (j : Nat) :
    -(stepSize P w j:Int)-7≤(clock P w).tap j := by
  let c := clock P w
  have d : c.distance j≤bound P w j := (Odometer.first_spec (c.delta j) (c.B j)).1
  have e : reach (stepSize P w j%143)≤7 :=
    (bounds _ (residue P w j)).2.1
  unfold bound at d
  change _≤(8:Int)-↑(c.distance j)
  omega

end Rule30.TrackChime.Short
