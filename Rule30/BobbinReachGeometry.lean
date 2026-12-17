import Rule30.BobbinReachPeriod

/-! Uniform geometry of a dyadic-clock tap on a board with a fixed western lock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

structure Board where
  clock : Clock
  shift : Int
  atSite : Int
  atTick : Nat
  phase : Nat
  power : Nat
  speed : clock.P=2^power
  wall : Locked (run (Copper.place clock.x shift) atTick) atSite phase


variable (B : Board)

def Board.initial := Copper.place B.clock.x B.shift
def Board.point (t : Nat) (r : Nat) := B.clock.tap r+↑t-B.shift
def Board.cut := B.atSite+11

theorem Board.change (r s : Nat) :
    Rightmost (frame (run B.initial s) (B.clock.P*2^r)) (run B.initial s) (B.point s r) := by
  have a := (B.clock.change r).after s
  have f (i : Int) :
      frame (run B.initial s) (B.clock.P*2^r) i=run (B.clock.row (2^r)) s (B.shift+i) := by
    rw [frame,initial,←run_add,Copper.translate]
    have z : B.clock.row (2^r)=Copper.place (run B.clock.x (B.clock.P*2^r)) (↑(B.clock.P*2^r:Nat)) := by
      funext j
      rw [Queue.Fast.Clock.row,frame,Copper.place,Int.add_comm]
    rw [z,Copper.translate,←run_add,Nat.add_comm s]
    congr 1;omega
  have g (i : Int) : run B.initial s i=run B.clock.x s (B.shift+i) :=
    Copper.translate _ _ _ _
  constructor
  · rw [f,g,point,show B.shift+(B.clock.tap r+↑s-B.shift)=B.clock.tap r+↑s by omega]
    exact a.1
  intro i l
  rw [f,g]
  exact a.2 _ (by unfold point at l;omega)

theorem Board.near (r : Nat) :
    B.atSite-↑(B.clock.P*2^r:Nat)-19≤B.point B.atTick r := by
  have p : B.clock.P*2^r=2^(B.power+r) := by rw [B.speed,Nat.pow_add]
  obtain ⟨j,l,u⟩ := barrier (r:=B.power+r) B.wall
  rw [←p] at l u
  exact Int.le_trans l (Int.le_of_not_gt fun h => u ((B.change r B.atTick).2 j h))

theorem Board.outside (r t : Nat) (h : B.atTick+B.clock.P*2^r+30<t) :
    B.cut<B.point t r := by
  have f := B.near r
  unfold cut point at *
  omega


end Rule30.ForwardLoom.Bobbin.Fifo.Reach
