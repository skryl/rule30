import Rule30.QueueVetoFuseTrackVelocityPatch
import Rule30.QueueVetoFuseTrackBoundaryCode

/-! A moving tap cannot retreat faster than the backward light cone
of a genuine clock change, with at most one Flare period of slack.
This lower bound and the stationary upper bound control the gap to
the tap, with no phase relationship at either end. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same bit)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
set_option maxRecDepth 8192
set_option Elab.async false

variable {c : Clock} {e : Encoding} {w : Word} {j i t r n : Nat} {a p g b : Int}

/-- Physical ticks are counted from the actual initial row. The signed
gap is positive for an endpoint strictly west of the moving tap. -/
def Near (c : Clock) (i t : Nat) (g : Int) :=
  ∃ p,Base (run c.x t) (c.tap i+↑t-g) p

def margin (c : Clock) (a : Int) := limit c-a+↑(startup c a)+308

theorem tap (h : Base c.x a p) (j : Nat) :
    a-2*↑(c.P*2^j:Nat)-143≤c.tap j := by
  apply Int.le_of_not_gt
  intro y
  have f := c.change j
  have e := f.2 (c.tap j+143) (by omega)
  rw [Clock.row,frame,h.below _ _ (by omega),h _ (by omega)] at e
  apply f.1
  rw [Clock.row,frame,h.below _ _ (by omega),h _ (by omega)]
  exact (same (by omega)).trans (e.trans (same (by omega)))

theorem distance (h : Base c.x a p) (f : Near c i t g) :
    ↑t-g≤2*↑(c.P*2^i:Nat)+margin c a := by
  obtain ⟨_,u⟩ := f
  have z := clockCeiling c h u
  have v := tap h i
  unfold margin
  omega

theorem encoded (u : c.x=e.row w) (f : Near c i t g) :
    ↑t-g≤2*↑(c.P*2^i:Nat)+margin c (e.start w) := by
  obtain ⟨p,h⟩ := f
  have v := Queue.Flare.Back.past h
  rw [u] at v
  have y := Boundary.extend v
  rw [←u] at y
  exact distance y ⟨p,h⟩

/-- The contact gap can grow with elapsed physical time. For r=1
this means simply g≤b. For r=513 it means g≤b+512*t/513. -/
def Close (r t : Nat) (g b : Int) := ↑t≤↑r*(↑t-g+b)

def Late (c : Clock) (j i t r : Nat) :=
  c.P*2^j+2*r*(c.P*2^i)≤t+c.P*c.E

def budget (c : Clock) (a b : Int) (r : Nat) :=
  ↑r*max 0 (margin c a+b)+↑(c.P*c.E:Nat)

def rank (c : Clock) (a b : Int) (r : Nat) :=
  Nat.log2 ((budget c a b r).toNat/c.P)

theorem launched {v : Word} (a : c.E+n=age j v) (l : c.P*n≤t)
    (h : r*2^i≤2^j*(body v+2)) : Late c j i t r := by
  have e := Nat.mul_le_mul_left 2 h
  have d : 2^j+2*r*2^i≤age j v := by
    rw [age,show 2*body v+5=1+2*(body v+2) by omega,Nat.mul_add,
      Nat.mul_one,Nat.mul_left_comm (2^j) 2,Nat.mul_assoc 2]
    omega
  rw [←a] at d
  have u := Nat.mul_le_mul_left c.P d
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm c.P (2*r)] at u
  unfold Late
  omega

theorem bounded (u : c.x=e.row w) (z : Late c j i t r) (f : Near c i t g)
    (l : Close r t g b) :
    ↑(c.P*2^j:Nat)≤budget c (e.start w) b r := by
  have y := encoded u f
  have v : ↑t-g+b≤2*↑(c.P*2^i:Nat)+max 0 (margin c (e.start w)+b) := by omega
  have q := Int.mul_le_mul_of_nonneg_left v (show (0:Int)≤↑r by omega)
  rw [Int.mul_add (↑r) (2*_),Int.mul_left_comm (↑r) 2,←Int.mul_assoc] at q
  have h := Int.ofNat_le.mpr z
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul (2*r),Int.natCast_mul 2,
    show ↑(2:Nat)=(2:Int) from rfl] at h
  unfold Close at l
  unfold budget
  omega

theorem rankBound {R : Nat} (u : c.x=e.row w) (z : Late c j i t r)
    (f : Near c i t g) (l : Close r t g b) (k : r≤R) :
    j≤rank c (e.start w) b R := by
  have h := bounded u z f l
  have v : budget c (e.start w) b r≤budget c (e.start w) b R := by
    unfold budget
    have y := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr k)
      (show 0≤max 0 (margin c (e.start w)+b) by omega)
    omega
  have y : 2^j≤(budget c (e.start w) b R).toNat/c.P := by
    rw [Nat.le_div_iff_mul_le c.positive,Nat.mul_comm]
    omega
  have m := Nat.two_pow_pos j
  exact (Nat.le_log2 (by omega : (budget c (e.start w) b R).toNat/c.P≠0)).mpr y

end Rule30.QueueVeto.FuseTrack.Velocity
