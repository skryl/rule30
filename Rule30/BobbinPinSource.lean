import Rule30.BobbinPinClock

/-! The first appended P bit reaches phase three on 11 and is necessary for growth. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def stop (a b : Bool) : Nat := if a then 9 else if b then 14 else 3

theorem exhaustion (h : (a && b)=false) (j : Nat) :
    line source (input a b) j=[] ↔ stop a b≤j := by
  have u : 0<stop a b ∧ line source (input a b) (stop a b)=[] ∧
      line source (input a b) (stop a b-1)≠[] := by
    cases a <;> cases b <;> first | contradiction | decide +kernel
  constructor
  · intro e
    by_cases q : stop a b≤j
    · exact q
    exact False.elim (u.2.2 (Hinge.blankAt e (by omega)))
  exact fun q => Hinge.blankAt u.2.1 q

theorem ancestor : Seam.High (input true true) 14 4 := by
  constructor
  · unfold Seam.Stable;decide +kernel
  · decide +kernel
  rfl

theorem grows : Pops.Growing (input true true) := by
  apply Seam.Ripe.growing (t:=14) (k:=0)
  unfold Seam.Ripe
  decide +kernel

theorem forever (i : Nat) : live true true i := by
  exact fun _ _ => Seam.live grows _

theorem ending (h : (a && b)=false) :
    live a b (stop a b) ∧ time a b (stop a b)<due := by
  have u : live a b (stop a b) := fun j l e => Nat.not_le_of_gt l ((exhaustion h j).mp e)
  have v := date a b u
  rw [(exhaustion h _).mpr (Nat.le_refl _)] at v
  have z : rate*age (stop a b) []<due := by cases a <;> cases b <;> decide +kernel
  rw [←v,Nat.mul_add] at z
  exact ⟨u,by unfold time;omega⟩

theorem exact (a b : Bool) :
    (∃ j,line source (input a b) j=[]) ↔ (a && b)=false := by
  constructor
  · rintro ⟨j,e⟩
    cases a <;> cases b <;> try rfl
    exact False.elim (Seam.live grows j e)
  intro h
  exact ⟨_,(exhaustion h _).mpr (Nat.le_refl _)⟩

theorem firstBirth (b : Bool) :
    line source (input true b) 1=[b,false]++P ∧
    line source (input true b) 3=true::(false::false::false::false::
      (if b then Y else [])) := by
  cases b <;> decide +kernel

theorem logical :
    ∀ y,line source y 1=[true,false,false,false,false,false,false] →
      line source y 19=[] ∧ line source y 18≠[] := by
  intro y h
  have q : line source y 1=line source [false,true,false,false,false,false,false,false] 1 := by
    rw [h];decide +kernel
  have e := Circuit.follows rfl q
  exact ⟨(e 18).trans (by decide +kernel),by rw [e 17];decide +kernel⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
