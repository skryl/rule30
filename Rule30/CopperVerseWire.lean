import Rule30.CopperVerseSocket

/-! The compiled source orbit has a unique moving parse forever. Through the selected launch, every head is a literal Rule 30 bit. Flipping that one bit there erases every old-head parse and reverses the later contact. -/
namespace Rule30.Copper.Verse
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

def root (a b : Nat) (v : Bool) := source P (word a b v)
def halts (a b : Nat) (v : Bool) := Track.Mirror.halts (left a b v) (right a b v)
def launch (a b : Nat) (v : Bool) := (rig a b).time (tape a b v) (chosen a b)

theorem interpret (a b : Nat) (v : Bool) :
    Track.Latch.Emitter P (word a b v) (halts a b v) :=
  Track.Latch.Script.correct Track.Mirror.program (pc a b v)

theorem continuing (a b : Nat) (v : Bool) (j : Nat) : live (rig a b).prog (tape a b v) j :=
  fun i _ => (interpret a b v).ongoing i

theorem physical (a b : Nat) (v : Bool) (j : Nat) :
    let q := rig a b
    let u := tape a b v
    let c := Chant.reader q u
    let x := Chant.moving q u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(iterateSource CTS.next (root a b v) j).tape) ∧
      ∃t,0<t ∧ (∀w,Move c (shape machine) x w ↔ w=t) ∧
        q.time u j+q.period*t=q.time u (j+1) :=
  Chant.simulation (rig a b) (tape a b v) j (continuing a b v (j+1))

theorem generated (a b : Nat) (v : Bool) {j : Nat} (l : j≤chosen a b) :
    (iterateSource CTS.next (root a b v) j).tape.head?=some (Chant.raw (rig a b) (tape a b v) j) :=
  Chant.literal (rig a b) (tape a b v) l (continuing a b v (j+1))

theorem capacity (a b : Nat) (v : Bool) (j : Nat) :
    (iterateSource CTS.next (root a b v) j).tape.length≤cap a b j := by
  have d := (Queue.Binary.reaches (c:=Chant.reader (rig a b) (tape a b v))
    rfl (continuing a b v j)).2.2
  change _≤(number a b v).log2+j*((host a b 0).width-1) at d
  refine Nat.le_trans d (Nat.add_le_add_right ?_ _)
  cases v
  · exact Nat.le_max_left _ _
  exact Nat.le_max_right _ _

theorem earlyEnough (a b : Nat) (v : Bool) :
    (rig a b).strobe (tape a b v) (chosen a b)<reserve a b := by
  have g := bound _ (capacity a b v (chosen a b))
  have f := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos (chosen a b))
  rw [←Nat.pow_add] at f
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ (number a b v)) f

variable {a b : Nat} (h : a<b) (v : Bool)
include h
theorem active : launch a b v<(rig a b).tick :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (earlyEnough a b v) (setting h v).1)
    (Unison.bright (rig a b))

theorem launchBit :
    Chant.raw (rig a b) (tape a b v) (chosen a b)=v :=
  Option.some.inj ((generated a b v (Nat.le_refl _)).symm.trans (decision h v).2)

theorem wire :
    let q := rig a b
    run (Unison.changeBit q (tape a b v)) (q.tick-launch a b v) (Chant.port q)= !v :=
  (Unison.carries (rig a b) (tape a b v) (Nat.le_of_lt (active h v))).trans
    (congrArg Bool.not (contact h v))

theorem invalid (i : Nat) (w : Word) :
    let q := rig a b
    let u := tape a b v
    let y : Row := fun j => Unison.changeBit q u (j-Chant.base q+↑(launch a b v))
    ¬parse (Chant.reader q u) q.width y i (v::w)=true := by
  have g := (Queue.Binary.reaches (c:=Chant.reader (rig a b) (tape a b v))
    rfl (continuing a b v (chosen a b))).2.1
  have r : ∃t,(state (rig a b).prog (tape a b v) (chosen a b)).tape=v::t := by
    have s := (decision h v).2
    change (state (rig a b).prog (tape a b v) (chosen a b)).tape.head?=some v at s
    exact List.head?_eq_some_iff.mp s
  obtain ⟨t,e⟩ := r
  rw [e] at g
  exact Unison.rejected (rig a b) (tape a b v) v t g i w

end Rule30.Copper.Verse
