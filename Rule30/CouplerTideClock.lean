import Rule30.CouplerTideLoop

/-! Both variants use the same eleven-tick Binary clock and a
single calibration for both tapes. The choice of rank targets
either the last generated zero or the first empty launch. -/
namespace Rule30.Coupler.Tide
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Flare
open Queue.Flare.Resend.Drain (program)
open Queue.Flare.Focus.Path (state successor live plus)
open Pulse (Word)
open CTS (initial next halted)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false


def seed := Rounds.clock 0 1 0 0 0
  ((Rounds.initial 0 1).returns (k:=0) (by decide))

theorem header : Binary.Loaded seed program := by unfold Binary.Loaded;decide +kernel

def rank (n : Nat) (empty : Bool) := if empty then finish n else last n
def expected (empty : Bool) : Word := if empty then [] else [false]
def base (n : Nat) (b : Bool) := Binary.age 0 (tape n b)
def offset (n : Nat) := 4*n+2
def duration (n : Nat) (empty : Bool) :=
  Binary.age (rank n empty) (expected empty)-base n true
def date (n : Nat) (empty : Bool) := 11*duration n empty
def pin (n : Nat) (empty : Bool) := Dispatch.pin seed (duration n empty)
def board (n : Nat) (empty b : Bool) :=
  Dispatch.board seed (offset n) (rank n empty) (base n true) (duration n empty) (base n b)
def clock (n : Nat) (empty b : Bool) :=
  Dispatch.reader seed (offset n) (rank n empty) (base n true) (duration n empty)
    (base n b) (d:=0) rfl
def units (n : Nat) (b : Bool) := Binary.elapsed program (tape n b)
def atTick (n : Nat) (b : Bool) (k : Nat) := 11*units n b k

variable (n : Nat) (empty b : Bool)

theorem enough : offset n≤rank n empty+1 ∧ rank n empty≤finish n := by
  unfold offset rank last finish high
  split <;> omega

theorem ages : base n false=base n true+2^offset n := by
  rw [base,base,gap,Binary.age,Binary.age,Binary.appended,length,
    show Binary.body [false]=1 by decide,offset,Nat.pow_succ 2 (4*n+1)]
  omega

theorem reached : (source n true (rank n empty)).tape=expected empty := by
  cases empty
  · rw [rank,if_neg (by decide),(finite n).2.1];rfl
  rw [rank,if_pos rfl,(finite n).2.2];rfl

theorem loaded : Binary.Loaded (clock n empty b) program :=
  Dispatch.loaded _ _ _ _ _ _ _ header

theorem fields :
    (clock n empty b).x=board n empty b ∧ (clock n empty b).P=11 ∧
    (clock n empty b).E=Binary.age 0 (tape n b) := ⟨rfl,rfl,rfl⟩

theorem follows (k : Nat) :
    (clock n empty b).row (units n b k)=Ruler.frame (board n empty b) (atTick n b k) := rfl

theorem actual : atTick n true (rank n empty)=date n empty := by
  have g := reached n empty
  unfold source at g
  rw [atTick,units,Binary.elapsed,g]
  rfl

theorem launch : Dispatch.contact seed (duration n empty)=date n empty := by
  rw [Dispatch.contact,show seed.P=1 from rfl,Nat.one_mul]
  rfl

theorem alignment : (clock n empty b).tap (rank n empty+1)+↑(date n empty)=pin n empty :=
  Dispatch.address _ _ _ _ _ _ (d:=0) rfl

theorem location : pin n empty=159+104*↑(date n empty) := by
  rw [pin,Dispatch.pin,launch]
  unfold Key.tap Focus.station Key.address gate
  omega

theorem contact : Key.Open (run (board n empty b) (date n empty))
    (Focus.station (date n empty)) true := by
  rw [board,←launch]
  exact Dispatch.arrival _ _ _ _ _ _ (enough n empty).1

theorem physical : run (board n empty b) (date n empty) (pin n empty)=b := by
  rw [board,pin,←launch]
  cases b
  · rw [ages]
    exact Dispatch.cold _ _ _ _ _ (enough n empty).1
  exact Dispatch.hot _ _ _ _ _ (enough n empty).1

end Rule30.Coupler.Tide
