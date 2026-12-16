import Rule30.CopperScaleSocket

/-! On the actual Script tape for each ordered pair, the phase-five head is X ≤ Y, and the same right-moving rank supplies that bit later to the receiver. -/
namespace Rule30.Copper.Scale
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
def rig (x y : Nat) := geometry (tape x y).length
def bit (x y : Nat) := decide (x≤y)
def row (x y : Nat) := code.row (tape x y)
def initial (x y : Nat) := Track.Latch.initial Track.Latch.Script.P
  (Track.Latch.Script.word Track.Mirror.program (Track.Mirror.start x y))

structure Reads (q : Socket) (u : Word) (b : Bool) : Prop where
  phase : (state q.prog u q.command).phase.val=5
  head : (state q.prog u q.command).tape.head?=some b
  earlier : q.time u q.command<q.tick
  contact : run (Chant.board q u) q.tick (Chant.port q)=b

theorem aligned {a b : Nat} {v : Bool} (h : Valid a b v) :
    (Verse.step a b v).phase.val=5 ∧ (Verse.step a b v).tape.head?=some v := by
  rcases h with h|⟨rfl,rfl⟩
  · exact Verse.decision h v
  exact equalDecision a

theorem sameHost (a b m n : Nat) : (Verse.host a b m).prog=(Verse.host a b n).prog := rfl

theorem ordered {a b : Nat} {v : Bool} (h : Valid a b v) :
    Reads (socket a b) (Verse.tape a b v) v := by
  obtain ⟨j,k⟩ := aligned h
  obtain ⟨l,c⟩ := calibration h
  refine ⟨j,k,?_,?_⟩
  · rw [Socket.time,Socket.tick]
    apply Nat.mul_lt_mul_of_pos_left _ (Unison.bright (socket a b))
    have st : (socket a b).strobe=(Verse.rig a b).strobe := by
      funext u
      unfold Socket.strobe
      rw [socket,Verse.rig,sameHost a b (date a b) (Verse.delay a b)]
    rw [st,show (socket a b).command=Verse.chosen a b from rfl,
      show (socket a b).elapsed=date a b from rfl]
    exact Nat.lt_of_lt_of_le (Verse.earlyEnough a b v) l
  rw [Unison.readPort]
  exact c

theorem setup (x y : Nat) : rig x y=socket (min x y) (max x y) := by
  rw [rig,geometry,decode]

theorem swapped (x y : Nat) : rig x y=rig y x := by
  rw [setup,setup,Nat.min_comm,Nat.max_comm]

theorem reads (x y : Nat) : Reads (rig x y) (tape x y) (bit x y) := by
  rw [setup,bit]
  by_cases h : x≤y
  · rw [Nat.min_eq_left h,Nat.max_eq_right h,decide_eq_true h]
    exact ordered (a:=x) (b:=y) (v:=true) (by rcases Nat.eq_or_lt_of_le h with e|e;exact Or.inr ⟨e,rfl⟩;exact Or.inl e)
  have g := Nat.lt_of_not_ge h
  rw [Nat.min_eq_right (Nat.le_of_lt g),Nat.max_eq_left (Nat.le_of_lt g),decide_eq_false h]
  exact ordered (a:=y) (b:=x) (v:=false) (Or.inl g)

theorem supplies (x y : Nat) :
    run (row x y) (rig x y).tick (Chant.port (rig x y))=bit x y := by
  rw [row,installed]
  exact (reads x y).contact

theorem liveAll (x y j : Nat) : live (rig x y).prog (tape x y) j :=
  fun i _ => (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).ongoing i

theorem literal (x y : Nat) {j : Nat} (h : j≤(rig x y).command) :
    (iterateSource CTS.next (initial x y) j).tape.head?=some (Chant.raw (rig x y) (tape x y) j) :=
  Chant.literal (rig x y) (tape x y) h (liveAll x y (j+1))

theorem rawHead (x y : Nat) : Chant.raw (rig x y) (tape x y) (rig x y).command=bit x y :=
  Option.some.inj ((literal x y (Nat.le_refl _)).symm.trans (reads x y).head)

end Rule30.Copper.Scale
