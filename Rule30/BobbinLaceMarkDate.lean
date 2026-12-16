import Rule30.BobbinLaceMarkEnd

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! The local sender acts before the selected command completes.
The stationary 01 report is strictly after actual exhaustion. -/
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (program rate)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state)

variable (u : Pairs) (k : Nat)

theorem through (j : Nat) (l : same u → j≤endAt u.length) :
    Queue.Flare.Focus.Path.live program (input u) j := by
  intro i g e
  obtain ⟨h,f⟩ := (exactEnd u i).mp e
  exact (Nat.not_lt_of_le (Nat.le_trans (l h) f)) g

theorem endpoint (h : same u) :
    Board.commandAt (input u) (endAt u.length)=(board u k).unit*(board u k).size*160 := by
  let b := board u k
  have v := (Queue.Binary.reaches (b.initialAge (input u))
    (through u (endAt u.length) (fun _ => Nat.le_refl _))).2.1
  have z : (state program (input u) (endAt u.length)).tape=[] :=
    (exactEnd u _).mpr ⟨h,Nat.le_refl _⟩
  change Board.epoch (input u)+Board.stamp (input u) (endAt u.length)=_ at v
  rw [Board.commandAt,v,z,age,Queue.Binary.body]
  change rate * (2^endAt u.length * 5) = rate * 2^index u.length * 2^width u.length * 160
  rw [show endAt u.length=index u.length+width u.length+5 by unfold endAt index width;omega,
      Nat.pow_add,Nat.pow_add,←Nat.mul_assoc rate,←Nat.mul_assoc rate,←Nat.mul_assoc rate]
  rw [Nat.mul_assoc _ (2^5)]

theorem later (h : same u) :
    Board.commandAt (input u) (endAt u.length)<(board u k).due := by
  let b := board u k
  rw [endpoint u k h]
  change b.unit*b.size*160<b.due
  have d : b.unit*(b.size*4)≤b.release := by
    unfold Board.release
    apply Nat.mul_le_mul_left
    omega
  rw [←Nat.mul_assoc] at d
  unfold Board.due Board.links Board.trigger Board.land
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
