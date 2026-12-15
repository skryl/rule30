import Rule30.CompassGrowthCounterRaceReboundResult

/-!
A race with a second use for its incoming front. The lower
timer decides whether a stationary signal gets through. While
it is still far away, a reader performs several ternary passes
on the very same upper wave. The first pass may start with an
arbitrary accumulator X, at site 858X.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Stop (detector)
open Rebound (Front scan pin digit)

structure Board where
  h : Nat
  u : Nat
  deriving Repr,DecidableEq

def Board.initial (b : Board) := March.physical b.h b.u
def Board.atTick (b : Board) (t : Nat) := run b.initial t
def Board.date (b : Board) (x m : Nat) := 858*(b.u-(2*x+m))
def Board.alarm (b : Board) := 858*b.u+26
def east (x : Nat) : Int := 858*↑x
def quote (x m : Nat) := x+m/3

structure Room (b : Board) (x m : Nat) : Prop where
  active : 0<m
  bound : 2*x+m≤b.u
  clear : b.u≤b.h+(2*x+m)

inductive Ready (b : Board) : Nat → Nat → Nat → Prop where
  | hot {x m : Nat} (room : Room b x m) (one : digit m=1) (wins : b.u≤b.h) : Ready b x m 0
  | cold {x m : Nat} (room : Room b x m) (two : digit m=2) (lost : b.h<b.u) : Ready b x m 0
  | pass {x m k : Nat} (room : Room b x m) (zero : digit m=0)
      (later : Ready b 0 (quote x m) k) : Ready b x m (k+1)

variable {b : Board} {x m i t k : Nat}

theorem Ready.room (a : Ready b x m k) : Room b x m := by cases a <;> assumption

theorem Board.later (b : Board) (t k : Nat) :
    run (b.atTick t) k=b.atTick (t+k) := (run_add _ _ _).symm

theorem Board.quiet (a : t<b.alarm) : ¬detector.fires (b.atTick t) :=
  March.silent (by unfold March.testY;unfold Board.alarm at a;omega)

theorem Board.dark (l : t+k≤b.alarm) : ∀n<k,¬detector.fires (run (b.atTick t) n) := by
  intro n h
  rw [Board.later]
  exact Board.quiet (by omega)

theorem Board.positive (h : b.u≤b.h) (l : t≤b.alarm) :
    detector.eventually (b.atTick t) := by
  refine ⟨b.alarm-t,?_⟩
  rw [Board.later,Nat.add_sub_of_le l]
  exact (March.trace h).1

theorem Board.negative (h : b.h<b.u) (t : Nat) : ¬detector.eventually (b.atTick t) :=
  March.later (March.never h) t

def slab (b : Board) (x m t : Nat) : Row := fun j =>
  run (upper (3*b.u)) (b.date x m+t) (east x+j)

theorem Room.raw (a : Room b x m) (j : Int) (l : ↑t≤j+25) :
    b.atTick (b.date x m+t) (east x+j)=slab b x m t j := by
  have g := a.clear
  exact above _ _ _ (by unfold Board.date right change east;omega)

theorem Room.front (a : Room b x m) (t : Nat) : Front m t (slab b x m t) := by
  have h := (Rebound.openWave b.u).after (b.date x m+t)
  rw [Nat.zero_add] at h
  have s := a.bound
  have e : Queue.Flare.center (Rebound.site b.u) (18+(b.date x m+t))=
      east x+Queue.Flare.center (Rebound.site m) (18+t) := by
    rw [Rebound.frontSite,Rebound.frontSite]
    unfold Board.date east
    omega
  unfold Front Queue.Flare.Wave at *
  rw [e,show (18+(b.date x m+t))%26=(18+t)%26 by unfold Board.date;omega] at h
  constructor
  · intro j l
    rw [slab,h.1 _ (by omega)]
    apply Queue.Flare.same
    unfold Queue.Flare.phase Board.date
    omega
  have g := h.2
  rw [Center.words_equal (x:=slab b x m t)
    (y:=run (upper (3*b.u)) (b.date x m+t))
    (b:=east x+Queue.Flare.center (Rebound.site m) (18+t))
    (fun i _ => by simp only [slab,Int.add_assoc])]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
