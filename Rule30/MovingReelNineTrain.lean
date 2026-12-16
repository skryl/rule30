import Rule30.MovingReelNineProof

/-!
Arbitrary reports at 88-tick spacing. Every report sends a triple
on one pin and exactly one alarm at a second station. The sender
works both before and after the first positive report.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open HiddenTile.Ivy.Fifo (Word)
open Sieve (field)
open Horn (Open Live span)
open Gauge (base)

def pairOff : Word := [false,false]
def shot (b : Bool) (y : Row) :=
  if b then send (field y 0 pairOff) else field y 0 (block false)
def train : Word → Row
  | [] => base
  | b::w => shot b (train w)

variable {z y : Row} {i t k : Nat} {b : Bool} {w : Word}

theorem mount (a : Open y) (b : Bool) : Open (shot b y) := by
  rw [shot]
  split
  · exact install (a.field _ _)
  exact a.field _ _

theorem loaded (w : Word) : Open (train w) := by
  induction w with
  | nil => exact Horn.fresh.opened
  | cons _ _ ih => exact mount ih _

theorem deliver (f : Live z (shot b y)) (a : Open y) : Live (run z 88) y := by
  cases b
  · exact after (n:=0) (w:=block false) f a
  rw [show 88=66+22 by decide,run_add]
  exact after (n:=0) (w:=pairOff) (.inr (sent f)) a

theorem contact (f : Live z (shot b y)) (a : Open y) (l : t<3) : run z t (-17)=b := by
  cases b
  · exact gap (y:=field y 1 (block false).tail) f (a.field _ _) l
  exact pin f (a.field _ _) l

theorem shotTime (f : Live z (shot b y)) (a : Open y) (l : t<88) :
    lit (run z t) ↔ b=true ∧ t=22 := by
  cases b
  · exact iff_of_false (Horn.Live.dark (n:=0) (w:=block false) f a l) (by simp)
  simp only [true_and]
  by_cases h : t<66
  · exact once f (a.field _ _) h
  rw [show t=66+(t-66) by omega,run_add]
  exact iff_of_false (Horn.Live.dark (n:=0) (w:=pairOff) (.inr (sent f)) a
    (k:=t-66) (by change t-66<22;omega)) (by omega)

theorem allPins (f : Live z (train w)) (i : Nat) (l : t<3) :
    atPin z i t=true ↔ w[i]?=some true := by
  induction w generalizing i z with
  | nil => simp [silence f i l]
  | cons b w ih =>
    rw [train] at f
    cases i with
    | zero =>
      rw [atPin,Nat.mul_zero,Nat.zero_add,contact f (loaded w) l]
      simp
    | succ i =>
      rw [atPin,Nat.mul_succ,Nat.add_comm (88*i),Nat.add_assoc,run_add,
        List.getElem?_cons_succ]
      exact ih (deliver f (loaded w)) i

theorem allTimes (f : Live z (train w)) (t : Nat) :
    lit (run z t) ↔ ∃i,w[i]?=some true ∧ t=88*i+22 := by
  induction w generalizing t z with
  | nil =>
    exact iff_of_false (quiet f t) (by simp)
  | cons b w ih =>
    rw [train] at f
    by_cases h : t<88
    · rw [shotTime f (loaded w) h]
      constructor
      · rintro ⟨rfl,rfl⟩;exact ⟨0,rfl,rfl⟩
      rintro ⟨i,q,l⟩
      have d : i=0 := by omega
      subst i
      exact ⟨Option.some.inj q,by omega⟩
    rw [show t=88+(t-88) by omega,run_add,ih (deliver f (loaded w))]
    constructor
    · rintro ⟨i,q,l⟩
      exact ⟨i+1,q,by omega⟩
    rintro ⟨i,q,l⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨i,q,by omega⟩

end Rule30.MovingReel.Nine
