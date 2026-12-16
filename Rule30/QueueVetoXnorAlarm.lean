import Rule30.QueueVetoXnorBoard

/-! Vane stores this result on the same row as the moving eight-rule
machine. No further contact or observer decision is needed. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready)
open Beacon.Long (test)

variable {x : Row} {m j : Nat} {a b : Bool}

theorem loaded (g : Vane.Armed x) : Ready x (Octet.issue (Vane.chamber Vane.control)) 5 :=
  ⟨g.base.trans Vane.released,g.word⟩

theorem atPort (m : Nat) (a b : Bool) :
    run (board m a b).x 13732 278=decide (a=b) ∧
    run (board m a b).x 13732 279=decide (a≠b) ∧
    run (board m a b).x 13732 280=true :=
  bits (loaded (ready m a b)) (admitted _ _ _)

theorem value (m : Nat) (a b : Bool) : Octet.sample (board m a b).x=decide (a=b) :=
  sample (loaded (ready m a b)) (admitted _ _ _)

theorem watch (g : Vane.Armed x) (f : Flight x a b) (dense : Bool)
    (i u : Nat) (l : u<1048576) :
    test Beacon.Long.count dense x (1048576*i+u) ↔
      (i%2=0 ∧ 0<i ∧ a=b) ∧ u=16671 := by
  have z := Vane.blank (Vane.loaded g (i+1))
  rw [Nat.mul_succ,run_add] at z
  rw [Beacon.Long.shift,Vane.detector (Vane.loaded g i) z dense l,Vane.reg,Vane.phase,
    sample (loaded g) f,decide_eq_false_iff_not]
  by_cases e : i=0
  · subst i;simp
  rw [if_neg e]
  cases a <;> cases b <;> simp [Vane.remembered] <;> omega

theorem alarm (g : Vane.Armed x) (f : Flight x a b) (dense : Bool) (t : Nat) :
    test Beacon.Long.count dense x t ↔ a=b ∧ ∃k,t=2097152*(k+1)+16671 := by
  have z := watch g f dense (t/1048576) (t%1048576) (by omega)
  rw [Nat.div_add_mod] at z
  rw [z]
  constructor
  · rintro ⟨⟨_,_,e⟩,_⟩
    exact ⟨e,t/2097152-1,by omega⟩
  rintro ⟨e,k,rfl⟩
  exact ⟨⟨by omega,by omega,e⟩,by omega⟩

theorem extent (m : Nat) (a b : Bool) :
    (Latch.initial P (input m a b)).tape.length=8*total m := by
  change (Weave.input (input m a b)).length=_
  rw [Weave.length,width]

theorem late (z : Triple (Latch.initial P (input m a b)) j) : 8*total m≤j+10 := by
  by_cases l : j<(Latch.initial P (input m a b)).tape.length
  · rw [←extent m a b]
    exact (Triple.cross (Triple.first _) z.1 z.2.1 l).2
  rw [extent] at l
  omega

theorem precise (m : Nat) (a b dense : Bool) (t : Nat) :
    test Beacon.Long.count dense (board m a b).x t ↔
      (∃j,Triple (Latch.initial P (input m a b)) j) ∧ ∃k,t=2097152*(k+1)+16671 := by
  rw [(source m a b).explicit]
  exact alarm (ready m a b) (admitted m a b) dense t

theorem physical (m : Nat) (a b dense : Bool) :
    (∃t,test Beacon.Long.count dense (board m a b).x t) ↔
      ∃j,Triple (Latch.initial P (input m a b)) j := by
  constructor
  · rintro ⟨t,h⟩
    exact ((precise _ _ _ _ _).mp h).1
  intro z
  exact ⟨2113823,(precise ..).mpr ⟨z,0,rfl⟩⟩

theorem external (m : Nat) (a b dense : Bool) (lag : Nat) :
    (∃t,test Beacon.Long.count dense (board m a b).x t) ↔ Trio.locked ((board m a b).received lag) := by
  rw [physical,(board m a b).detect (source m a b),(source m a b).explicit]

end Rule30.QueueVeto.Xnor
