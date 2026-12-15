import Rule30.CompassBellApertureSevenSoundRewind

/-! One calendar before taking moving frames. The initial prefix
affects just the elapsed time in that preinstalled trajectory.
Both active bodies use the same frame shift. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open SparseTag
open ForwardLoom.Lens (factor)

def factorP := factor 433
def period := Later.ref.P*factorP
def high (p n : Nat) (b : Bool) := 2^(42*p)*body (Ratio.raw n b)
def hold (p n : Nat) := Tide.rank p n-high p n true
def start (p n : Nat) := period*hold p n
def inputAge (xs : Bits) := ignite 0 (Tide.pads xs)
def stages (xs : Bits) := 13*(Later.ref.P*inputAge xs)
def delay (xs : Bits) := 533*stages xs
def opening (xs : Bits) (n : Nat) := period*Tide.age xs n
def position (xs : Bits) (n : Nat) := Shell.base (opening xs n) (40*stages xs)+33
def first (xs : Bits) (n : Nat) := Shell.date (opening xs n) (40*stages xs)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem factorEq : factorP=6929 := rfl

theorem periodEq : period=2^35*6929 := by
  rw [period,show Later.ref.P=2^35 from Extended.period,factorEq]

theorem split :
    Tide.entry xs n b=high xs.length n b+inputAge xs := by
  rw [Tide.entry,Tide.raw,added,Rotor.Front.Pair.Compass.Queue.limit,Tide.width,Nat.zero_add,
    show 3*(14*xs.length)=42*xs.length by omega]
  rfl

theorem gap (p : Nat) : high p n false=high p n true+Tide.gap p n := by
  have h := Tide.difference (List.replicate p false) n
  rw [split,split,List.length_replicate] at h
  omega

theorem retained : inputAge xs+Tide.age xs n=hold xs.length n := by
  have h := Tide.arrival xs n
  rw [split] at h
  rw [hold];omega

theorem stamp (p : Nat) : high p n true+hold p n=Tide.rank p n := by
  have h := Tide.arrival (List.replicate p false) n
  rw [split,List.length_replicate] at h
  rw [hold];omega

theorem advancing : delay xs=period*inputAge xs := by
  rw [delay,stages,period,factorEq,Nat.mul_assoc Later.ref.P,
    Nat.mul_left_comm Later.ref.P 6929]
  omega

theorem fits : 533*stages xs+opening xs n=start xs.length n := by
  change delay xs+_=_
  rw [advancing,opening,start,←Nat.mul_add,retained]

theorem earlier : delay xs<opening xs n := by
  rw [advancing,opening]
  have h := (Later.later xs n).1
  rw [split] at h
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by rw [periodEq];decide)

theorem mark : opening xs n=6929*(Extended.pair xs n).time := by
  rw [opening,period,factorEq,Envelope.Pair.time,Extended.age,
    Nat.mul_comm Later.ref.P, Nat.mul_assoc]
  rfl

theorem port : Later.line (start xs.length n)+↑(opening xs n)=position xs n :=
  atPort (fits xs n)

theorem inside (j : Nat) (l : 4*j≤opening xs n) :
    let q := Extended.pair xs n
    let k := Tide.index xs.length n
    let A := opening xs n
    let F := first xs n+1677*j
    6929*q.start true k=A ∧ A<F ∧ F+98<6929*q.start true (k+1) := by
  let q := Extended.pair xs n
  have e : q.start true (Tide.index xs.length n)=q.time := q.markedTime
  have a : Shell.date q.time q.time<q.start true (Tide.index xs.length n+1) :=
    (q.timer _ (Nat.le_refl _)).2.1
  have h : opening xs n=6929*q.time := mark xs n
  have z := earlier xs n
  unfold delay at z
  refine ⟨(congrArg (6929*·) e).trans h.symm,?_,?_⟩
  · unfold first Shell.date;omega
  change first xs n+1677*j+98<6929*q.start true (Tide.index xs.length n+1)
  unfold first Shell.date at *
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
