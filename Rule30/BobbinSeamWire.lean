import Rule30.BobbinSeamRay

/-! A FIFO symbol has a raw influence on its scheduled head observation, even for arbitrary delays. -/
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


theorem alive {d : Bool} (e : line source (A.input u) i=d::w) :
    Hinge.active A u (i+1) := by
  intro n l g
  have h := Hinge.blankAt (w:=A.input u) (i:=n) g (show n≤i by omega)
  rw [e] at h
  cases h

structure Wire (i k : Nat) (d : Bool) : Prop where
  start : ∃ w v : Word,w.length=k ∧ line source (A.input u) i=w++d::v ∧
      Hinge.now A u i (site A u i k)=(mask A u i w ^^ d)
  ray : site A u i k+↑(Hinge.time A u (i+k)-Hinge.time A u i)=site A u (i+k) 0
  readout : Hinge.now A u (i+k) (site A u (i+k) 0)=(mask A u (i+k) [] ^^ d)
  scheduled : Hinge.Command A u (i+k) (phase (i+k)) d (birth (phase (i+k)))
  prior : ∀ j,j<i+k →
    flipRaw A u i k (Hinge.time A u j) (site A u j 0)=Hinge.now A u j (site A u j 0)
  touched : flipRaw A u i k (Hinge.time A u (i+k)) (site A u (i+k) 0)=
      !(Hinge.now A u (i+k) (site A u (i+k) 0))
  loses : ∀ n v, ¬Hinge.parsed A u (i+k) (flipRaw A u i k (Hinge.time A u (i+k))) n (d::v)

theorem wire {d : Bool} (e : line source (A.input u) i=w++d::w') :
    Wire A u i w.length d := by
  have z : line source (A.input u) (i+w.length)=
      d::(w'++children (scan (phase i) w).ones) := sweep e
  have m := alive A u z
  have a : Hinge.active A u (i+w.length) := fun j h => m j (by omega)
  have c : Hinge.active A u i := fun j h => m j (by omega)
  exact ⟨⟨w,w',rfl,e,raw _ _ c e⟩,travels _ _ a,raw (w:=[]) _ _ a z,
    Hinge.command _ _ m rfl (by rw [z];rfl) rfl,fun _ h => earlierHeads _ _ a h,
    Bool.eq_not_of_ne (atHead _ _ a).1,erased _ _ a z⟩

theorem addressed {d : Bool} (e : (line source (A.input u) i)[k]?=some d) :
    Wire A u i k d := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
  have h := List.take_append_drop k (line source (A.input u) i)
  rw [List.drop_eq_getElem_cons l] at h
  have z := wire _ _ h.symm
  rwa [List.length_take,Nat.min_eq_left (Nat.le_of_lt l)] at z

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
