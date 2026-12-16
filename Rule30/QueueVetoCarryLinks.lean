import Rule30.QueueVetoCarryWrites

/-! All later mask and head reads on a single raw orbit. At a new
rank the tap is the first westward discrepancy between moving
snapshots, both available before either read. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank readAt cursor width origin period)
open Penta.Veil.Boot (seed seek)
variable (p : CTS.Program) (q : Panel) (w : Word) (k r : Nat)
variable (h : 2∣q.P) (l : w.length≤k+1)
local notation "S" => seed q w
local notation "C" => device p q w (seed q w) k r h

def tick (q : Panel) (u : Nat) := 1+q.P*u
def value (x : Row) (q : Panel) (a : Int) (u : Nat) (i : Int) :=
  run x (tick q u) (i+a+↑(tick q u))

theorem anyRay (j : Int) (u : Nat) :
    (C).row u j=value (Rekey.station p q w k r) q (Rekey.offset p q w S k r) u j :=
  translated ..

theorem first (j : Nat) :
    Rightmost (value (Rekey.station p q w k r) q (Rekey.offset p q w S k r) (2^j))
      (value (Rekey.station p q w k r) q (Rekey.offset p q w S k r) 0) ((C).tap j) := by
  have eq (u : Nat) : (C).row u=
      value (Rekey.station p q w k r) q (Rekey.offset p q w S k r) u :=
    funext (fun i => anyRay p q w k r h i u)
  rw [←eq,←eq,(C).zero]
  exact (C).change j

theorem earlierTap (i j : Nat) (z : i<j) : (C).tap (rank j)<(C).tap (rank i) :=
  (C).decreasing (by unfold rank;omega)

variable (live : ∀n,line p w n≠[])
include l live

theorem every (j : Nat) (u : w.length≤j) :
    let y := Rekey.station p q w k r
    let a := Rekey.offset p q w S k r
    let b := (C).tap (rank j)
    let t := Reader.walk p C (w.length+j)
    ∃n i v d,
      Reader.write p C (Reader.walk p C (w.length+n))=v ∧ j=n+(line p w n).length+i ∧
      d=Penta.Veil.due w.length (n+(line p w n).length) v.length ∧
      n<j ∧ i<v.length ∧ readAt (Reader.walk p C (w.length+n))<d ∧
      2^(rank j)<d ∧ d<t ∧ t<readAt t ∧
      value y q a d b=Reader.mask C w.length j ∧ value y q a (readAt t) b=v.getD i false := by
  dsimp only
  have g := Reader.history p C w (loads p q w k r h l) (flags p q w k r h l) live j u
  simp only [anyRay] at g
  exact g

theorem indefinitely (T : Nat) :
    let y := Rekey.station p q w k r
    let a := Rekey.offset p q w S k r
    ∃j d, k<j ∧ w.length≤j ∧ T<tick q (2^(rank j)) ∧
      2^(rank j)<d ∧ d<Reader.walk p C (w.length+j) ∧
      (C).tap (rank j)<q.tap (rank k) ∧
      value y q a d ((C).tap (rank j))=Reader.mask C w.length j := by
  let j := T+k+w.length+1
  obtain ⟨d,b,c,u⟩ := Reader.tapsReady p C w (loads p q w k r h l) (flags p q w k r h l)
    live j (by unfold j;omega)
  refine ⟨j,d,by unfold j;omega,by unfold j;omega,?_,b,c,?_,?_⟩
  · have z := Nat.lt_two_pow_self (n:=rank j)
    have a : 0<q.P := q.e.positive _
    have g := Nat.le_mul_of_pos_left (2^(rank j)) a
    unfold tick
    unfold rank j at *
    omega
  · rw [←kept p q w S k r h (rank k) (Nat.le_refl _)]
    exact earlierTap p q w k r h k j (by unfold j;omega)
  rw [←anyRay p q w k r h]
  exact u

end Rule30.QueueVeto.Carry
