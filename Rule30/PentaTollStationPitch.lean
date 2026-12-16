import Rule30.PentaTollStationPlate
import Rule30.PentaPitchSource

/-! Reading Pitch's specification as a sequence of two-bit
states and single-bit emissions. These definitions are used only
in correctness proofs. The installation below reads only the
initial bundle and the static control. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback hiding period
set_option Elab.async false

structure Driver (Q : Type) where
  p : Counter.Program Q
  c : Pitch.Code Q
  d : Triad.Token Q
  s : Two.Config Q

namespace Driver
variable {Q : Type} (u : Driver Q)

def N := (Pitch.start u.c u.s).length
def D := Pitch.width u.c.size
theorem wide : 1<u.D := by rw [D,Pitch.width];have := u.c.large;omega
theorem pos : 0<u.D := Nat.zero_lt_of_lt u.wide
def line : Line := ⟨u.D,u.N,u.pos,Pitch.nonempty u.c u.s⟩

def label (j : Nat) := Pitch.letter u.c u.d j
def control (j : Nat) := Triad.toggle u.p (u.label j)
def alert (j : Nat) := Triad.alert u.p (u.label j)
def test (j h : Nat) (q : Bool) := Pitch.test u.p u.c (u.label j) q h
def initial (j : Nat) := (Pitch.start u.c u.s)[j]?.join.isSome

def points := Pitch.play u.p u.c u.d u.s
def physical (j : Nat) := (u.points j).2
def flag (j : Nat) := Pitch.flag u.p u.c u.d u.points j

def acc (w : Nat → Bool) : Nat → Bool
  | 0 => false
  | j+1 => xor (acc w j) (w j && u.control j)
def phase := u.acc u.physical

theorem init (j : Nat) (a : j<u.N) : u.physical j=u.initial j := by
  unfold N at a
  rw [physical,points,Pitch.play,if_pos a]
  rfl

theorem blank (j : Nat) (a : u.N≤j) : u.initial j=false := by
  rw [initial,List.getElem?_eq_none a];rfl

theorem held (j : Nat) :
    Five.Held (u.points j).1 ((Pitch.supply u.p u.c u.d).stock j) (Tern.phase (u.phase j)) := by
  have g := Pitch.actual u.p u.c u.d u.s
  induction j with
  | zero => exact g.row
  | succ j ih =>
    rw [points,g.advance]
    exact (Pitch.slot u.c.large (Pitch.prepare ih) (u.physical j)).2.1

theorem indicated (j : Nat) :
    u.flag j=(u.alert j && u.physical j && !(u.phase j)) := by
  rw [flag,Pitch.flag,Pitch.choice u.c.large (Pitch.prepare (u.held j))]
  change (u.alert j && (u.physical j && decide (u.phase j=false)))=_
  cases u.alert j <;> cases u.phase j <;> cases u.physical j <;> rfl

theorem child (j h : Nat) (l : h<u.D) :
    u.physical (u.N+u.D*j+h)=(u.physical j && u.test j h (u.phase j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,test,Pitch.tests]
  exact (Pitch.carry u.p u.c u.d u.s j h l).trans
    (Pitch.sends u.c (Pitch.prepare (u.held j)) (u.label j) (u.physical j) h)

end Driver
end Rule30.Penta.Toll.Station
