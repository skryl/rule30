import Rule30.DoubleRelayBobbinTrackRetryColumnSample

/-! Start the next search after the previous deadline, with
arbitrarily many further missed periods. A plan selects either the
single column or the independent pattern detectors. Neither one
reads the command head before selecting the appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

structure Plan where
  single : Bool
  power : Nat
  missed : Nat
  arm : Nat
  deriving Repr

variable (q : Panel) (p : Plan) (j t cutoff : Nat)

def period := q.P*2^j*8
def index := cutoff/period q j + p.missed
def release := origin q j (p.power+1) (index q p j cutoff) t
def wait := min p.arm (reach q (j+1))
def finish := release q p j t cutoff+q.distance (j+2)+2
def issue (x : Row) :=
  let T := release q p j t cutoff
  let d := reach q (j+1)
  let a := wait q p j
  let c := port q (j+1)+↑T
  let e := port q (j+2)+↑T
  let y := run x (T+a)
  if p.single then decode q d j y c (trigger y c (d-a))
  else recognize y c e (reach q (j+2)-a)

theorem period_pos : 0<period q j :=
  Nat.mul_pos (Nat.mul_pos (q.e.positive q.i) (Nat.two_pow_pos _)) (by decide)

theorem ordered : cutoff+period q j*p.missed<release q p j t cutoff := by
  have u : cutoff<period q j*(cutoff/period q j+1) := by
    have g := Nat.mod_lt cutoff (period_pos q j)
    have h := Nat.mod_add_div cutoff (period q j)
    rw [Nat.mul_succ]
    omega
  have z : cutoff+period q j*p.missed<period q j*(index q p j cutoff+1) := by
    rw [index,Nat.add_right_comm,Nat.mul_add]
    exact Nat.add_lt_add_right u _
  apply Nat.lt_of_lt_of_le z
  apply Nat.le_trans _ (Nat.le_add_left _ t)
  unfold period echo
  rw [Nat.mul_assoc q.P, Nat.mul_assoc q.P, Nat.mul_assoc (2^j)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have h := Nat.le_mul_of_pos_left (index q p j cutoff+1) (Nat.two_pow_pos p.power)
  rw [Nat.pow_succ,Nat.mul_right_comm (2^p.power) 2]
  omega

theorem result {x : Row} {w : Word} (h : Ruler.frame x t=q.deck j w) :
    issue q p j t cutoff x=w.head? := by
  let T := release q p j t cutoff
  let a := wait q p j
  let d := reach q (j+1)
  let c := port q (j+1)+↑T
  let e := port q (j+2)+↑T
  let y := run x (T+a)
  have l : a≤d := Nat.min_le_right ..
  have m : d≤reach q (j+2) := by
    have : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
    unfold d reach;omega
  have f : First y c (d-a) := first_at q h (p.power+1) (index q p j cutoff) d a l (Nat.le_refl _)
  change (if p.single then decode q d j y c (trigger y c (d-a))
    else recognize y c e (reach q (j+2)-a))=_
  split
  · have r : Listen q d j y c w.head? :=
      trial q h (p.power+1) (index q p j cutoff) d a l (Nat.le_refl _)
    obtain ⟨s,g,z⟩ := r
    rw [triggered f (Nat.le_refl _),f.unique g,z]
  have z : Observe y c e w.head? := pair_at q h p.power (index q p j cutoff) a l
  exact recognized z f (by omega) (fun u =>
    ⟨_,Nat.le_refl _,other_at q h (p.power+1) (index q p j cutoff) a l u⟩)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
