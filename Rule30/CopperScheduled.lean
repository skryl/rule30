import Rule30.CopperReady

/-! One real operation, addressed in advance. Its first clearance
governs a clock that has been intact since initialization. Choosing
the operation, date and corresponding lower carrier is still external. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Repetition
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

variable (p : Program) (j : Nat) (b : Bool) (u : Word)

def sensor (D : Nat) (n : Nat) := port ((Queue.panel p).tap (j+1)) D-41*↑n

theorem scheduled (n : Nat) (a : date p j<n) :
    let s := device p j b u
    let x := installed p j b u
    let d := sensor p j (date p j) n
    s.Enabled p ∧ s.Pop x j (some b) (Queue.skip j b) ∧
      s.Move p.size (Queue.data p).length x (Queue.cost p j b u) ∧
      (Failed (run x) d ↔ b=true) ∧
      (b=true → Broken (run x) d (date p j+(72+129*n)+1)) := by
  have h := mounted p j b u
  have c := clean h.1 a
  let s := device p j b u
  have e : s.Enabled p := ⟨rfl,rfl⟩
  refine ⟨e,s.symbol e.1 _ _ _,(s.move e ..).mpr rfl,?_,?_⟩
  · exact (inTime h c).trans (by rw [trigger];simp)
  intro g
  exact (announce h c (by rw [trigger,g];rfl)).2

def lead (a : Nat) := (Queue.panel p).P*a+date p j

theorem appointment (v : Word) (a : Nat)
    (h : Queue.launch 0 v+a=Queue.launch j (b::u)) :
    let s := device p j b u
    let x := s.deck 0 v
    let T := lead p j a
    let d := port ((Queue.panel p).tap (j+1)) T
    s.q.after x a=installed p j b u ∧
      Coupler.Panel (run x T) d ∧ run x T (d+31)=(!b) := by
  let s := device p j b u
  let r := (Queue.panel p).tap (j+1)
  let x := s.deck 0 v
  let T := lead p j a
  let t := (Queue.panel p).P*a
  have f : frame x t=installed p j b u := by
    change s.q.after (s.row (Queue.launch 0 v)) a=s.row (Queue.launch j (b::u))
    rw [←s.add,h]
  have z (i : Int) : run x T (i+↑t)=run (installed p j b u) (date p j) i := by
    rw [←f,←physical]
    rfl
  have d : port r T=station p j+↑t := by unfold station port T lead r t;omega
  change _ ∧ Coupler.Panel (run x T) (port r T) ∧ run x T (port r T+31)=_
  rw [d]
  have k := mounted p j b u
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    rw [show station p j+↑t-↑i=station p j-↑i+↑t by omega,z]
    exact k.1 i
  · intro i l
    rw [show station p j+↑t+1+↑i=station p j+1+↑i+↑t by omega,z]
    exact k.2 i l
  rw [show station p j+↑t+31=station p j+31+↑t by omega,z,trigger]

end Rule30.Copper
