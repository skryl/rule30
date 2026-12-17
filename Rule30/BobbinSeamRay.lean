import Rule30.BobbinSeamTap

/-! Diagnostic edit on one newborn tap. All observations retain the unedited timestamps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


def flipRaw (i k : Nat) := edit (Hinge.row A u) (Hinge.time A u i) (site A u i k)

theorem displaced (i k : Nat) (t : Nat) (l : Hinge.time A u i≤t) :
    Rightmost (flipRaw A u i k t) (run (Hinge.row A u) t)
      (site A u i k+↑(t-Hinge.time A u i)) := by
  let z := Hinge.now A u i
  have h : Rightmost (CyclicScan.Duet.change z (site A u i k) true) z (site A u i k) := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true]
      simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have e := h.after (t-Hinge.time A u i)
  unfold z Hinge.now at e
  rw [←run_add,Nat.add_sub_of_le l] at e
  rw [flipRaw,edit,if_neg (by omega)]
  exact e

theorem atHead (a : Hinge.active A u (i+k)) :
    Rightmost (flipRaw A u i k (Hinge.time A u (i+k))) (Hinge.now A u (i+k))
      (site A u (i+k) 0) := by
  have c : Hinge.time A u i≤Hinge.time A u (i+k) := by
    cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt (Hinge.earlier _ _ a (by omega))
  have e := displaced A u i k _ c
  rwa [travels A u a] at e

theorem earlierHeads (a : Hinge.active A u (i+k)) (l : j<i+k) :
    flipRaw A u i k (Hinge.time A u j) (site A u j 0)=Hinge.now A u j (site A u j 0) := by
  have h : Hinge.active A u j := fun n g => a n (by omega)
  by_cases c : Hinge.time A u j<Hinge.time A u i
  · rw [flipRaw,edit,if_pos c]; rfl
  apply (displaced A u i k _ (Nat.le_of_not_lt c)).2
  have f := when A u h
  have g := when A u (i:=i) (fun n g => a n (by omega))
  have b := (Hinge.rig A u).baseClock.decreasing (j:=j+1+0) (k:=i+1+k) (by omega)
  unfold site Board.point tap
  omega

theorem erased (a : Hinge.active A u (i+k)) {d : Bool}
    (e : line source (A.input u) (i+k)=d::w) (n : Nat) (v : Word) :
    ¬Hinge.parsed A u (i+k) (flipRaw A u i k (Hinge.time A u (i+k))) n (d::v) := by
  have g := (Queue.Binary.reaches ((Hinge.rig A u).initialAge (A.input u)) a).2.1
  change (Hinge.clock A u).E + (Hinge.rig A u).stamp (A.input u) (i+k)=
    age (i+k) (line source (A.input u) (i+k)) at g
  rw [e] at g
  apply Queue.Binary.noHead g
  rw [←Hinge.moving _ _ a,Hinge.clock,Board.tap_eq]
  have b := atHead A u a
  refine ⟨b.1,fun r h => b.2 _ ?_⟩
  unfold site tap Board.point
  rw [Nat.add_zero]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
