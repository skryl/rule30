import Rule30.CopperPadClock

/-! Prepare a moving tap at an arbitrary rank k+1. Before the
last 31 ticks of its approach, a stationary point sees the blank
exterior followed by an undisturbed quiet clock. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

/-- The reference is blank to the east, with a single top one. -/
def anchor := lay 0 1 0
def rank := k+1
def span := 2^(rank k)*2^300
def date := span k-7
def ray : Int := 31-↑(date k)

theorem calm : Off anchor 0 := silent (k:=6) (by decide +kernel) 0

theorem empty (i : Int) (l : 0<i) : anchor i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [anchor,upper]
  simp

theorem fixed (i : Int) (l : 0≤i) : frame anchor 1 i=anchor i := by
  rw [frame,run,step,run,Int.natCast_one,Int.add_sub_cancel,empty (i+1) (by omega),
    empty (i+1+1) (by omega)]
  simp [localRule]

theorem nonzero (n : Nat) : 2^n%13≠0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

def ref : Clock where
  x := anchor
  P := 1
  E := 0
  d := 0
  B j := Copper.locate anchor 0 0 (2^j)
  H := fixed
  L j := by
    rw [Nat.one_mul]
    exact Copper.found (lower 0 1 0) (by decide) (nonzero j)

def distance := ref.distance (rank k)
def delay := 31+distance k
def entry := date k-delay k
def roof : Int := 0-↑(entry k)

theorem offset : ref.tap (rank k)=0-↑(distance k) := rfl

theorem budget : delay k+7≤span k := by
  have l : distance k≤Copper.locate anchor 0 0 (2^rank k) := (Odometer.first_spec ..).1
  have u : Copper.locate anchor 0 0 (2^rank k)≤
      ((0:Int)-Copper.bottom 0 (2^rank k)).toNat := (Odometer.first_spec ..).1
  have h : 0<2^rank k := Nat.two_pow_pos _
  unfold delay span
  unfold Copper.bottom at u
  omega

theorem late : delay k≤date k := by
  have := budget k
  unfold date
  omega

theorem sum : entry k+delay k=date k := Nat.sub_add_cancel (late k)

theorem enough : 31≤date k := by
  have := late k
  unfold delay at this
  omega

theorem full : date k+7=span k :=
  Nat.sub_add_cancel (Nat.le_trans (by omega : 7≤delay k+7) (budget k))

theorem position : ref.tap (rank k)=ray k+↑(entry k) := by
  have := sum k
  unfold delay at this
  rw [offset,ray]
  omega

theorem summit : roof k+↑(date k)=↑(delay k) := by
  have := sum k
  unfold roof
  omega

theorem strict : ray k<roof k := by
  have l : ref.tap (rank k)<ref.tap 0 := ref.decreasing (by unfold rank;omega)
  rw [position] at l
  have m : ref.tap 0=0-↑(ref.distance 0) := rfl
  unfold roof
  omega

end Rule30.QueueVeto.Generated
