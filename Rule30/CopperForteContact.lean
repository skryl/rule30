import Rule30.CopperForteInterval

/-! The contact, physical launch, exact command interval and long-write decision belong to the same trajectory. Every pair of natural counter values uses a single width-only encoder. -/
namespace Rule30.Copper.Forte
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
open Scale (Reads bit initial)
def rig (x y : Nat) := geometry (tape x y).length
def row (x y : Nat) := code.row (tape x y)

theorem read {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    Reads (socket a b) (Verse.tape a b v) v ∧
      Inside (socket a b) (Verse.tape a b v) (length a b) := by
  obtain ⟨j,k⟩ := Scale.aligned h
  have r := ordered h
  refine ⟨⟨j,k,?_,?_⟩,r⟩
  · have l := (socket a b).earlier (Verse.tape a b v) (i:=(socket a b).command)
      (j:=(socket a b).command+7) (fun i _ => (Verse.interpret a b v).ongoing i)
      (Nat.lt_add_of_pos_right (by decide : (0:Nat)<7))
    exact Nat.lt_trans l r.post
  rw [Unison.readPort]
  exact calibrated h

theorem setup (x y : Nat) : rig x y=socket (min x y) (max x y) := by
  rw [rig,geometry,Scale.decode]

theorem swapped (x y : Nat) : rig x y=rig y x := by
  rw [setup,setup,Nat.min_comm,Nat.max_comm]

theorem joint (x y : Nat) :
    Reads (rig x y) (tape x y) (bit x y) ∧ Inside (rig x y) (tape x y) (length (min x y) (max x y)) := by
  rw [setup,Scale.bit]
  by_cases h : x≤y
  · rw [Nat.min_eq_left h,Nat.max_eq_right h,decide_eq_true h]
    exact read (a:=x) (b:=y) (v:=true) (by
      rcases Nat.eq_or_lt_of_le h with e|e
      · exact Or.inr ⟨e,rfl⟩
      exact Or.inl e)
  have g := Nat.lt_of_not_ge h
  rw [Nat.min_eq_right (Nat.le_of_lt g),Nat.max_eq_left (Nat.le_of_lt g),decide_eq_false h]
  exact read (a:=y) (b:=x) (v:=false) (Or.inl g)

theorem board (x y : Nat) : row x y=Chant.board (rig x y) (tape x y) :=
  installed (tape x y)

theorem supplies (x y : Nat) :
    run (row x y) (rig x y).tick (Chant.port (rig x y))=bit x y := by
  rw [board]
  exact (joint x y).1.contact

theorem liveAll (x y j : Nat) : live (rig x y).prog (tape x y) j :=
  fun i _ => (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).ongoing i

theorem literal (x y : Nat) {j : Nat} (h : j≤(rig x y).command) :
    (iterateSource CTS.next (initial x y) j).tape.head?=some (Chant.raw (rig x y) (tape x y) j) :=
  Chant.literal (rig x y) (tape x y) h (liveAll x y (j+1))

theorem rawHead (x y : Nat) : Chant.raw (rig x y) (tape x y) (rig x y).command=bit x y :=
  Option.some.inj ((literal x y (Nat.le_refl _)).symm.trans (joint x y).1.head)

end Rule30.Copper.Forte
