import Rule30.CopperOctaveEncoding

/-! The all-time criterion for the width-scaled pair. An 01 at the fixed site is equivalent to eventual triple recurrence on every admissible input. The station anticipates the terminal cycle by recognizing a generated phase-five decision. -/
namespace Rule30.Copper.Octave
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
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def moving (q : Socket) (u : Word) (j : Nat) : Row :=
  fun i => frame (q.encoding.row u) (q.time u j) (i-q.station)

theorem normal (q : Socket) (u : Word) (j : Nat) (a : live q.prog u (j+1)) :
    let c := q.sender u
    let x := moving q u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(state q.prog u j).tape) ∧
    ∃t,0<t ∧ (∀v,Move c (shape q.prog) x v ↔ v=t) ∧
      q.time u j+q.period*t=q.time u (j+1) := by
  have actual : moving q u j=(q.sender u).row (q.strobe u j) := funext (q.physical u _)
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (c:=q.sender u) rfl
    (p:=q.prog) (w:=u) (k:=j) (fun i h => a i (by omega))
  obtain ⟨_,_,t,d,g,h,_⟩ := Queue.Binary.move (q.loaded u) rfl a
  rw [actual]
  refine ⟨Queue.Binary.parsed _ e l,t,d,g,?_⟩
  rw [Socket.time,Socket.time,Socket.strobe,←Nat.mul_add,h]

variable {h : Nat} (z : Fill h) (b : Bool)

theorem ongoing (j : Nat) :
    let q := rig z
    let c := q.sender (tape z b)
    let u := code.row (word z b)
    let x := fun i => frame u (q.time (tape z b) j) (i-q.station)
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(now z b j).tape) ∧
    ∃t,0<t ∧ (∀v,Move c (shape p) x v ↔ v=t) ∧
      q.time (tape z b) j+q.period*t=q.time (tape z b) (j+1) := by
  rw [mounted]
  exact normal _ _ _ (ready z b _)

theorem literal :
    let q := rig z
    run (row z b) (real q (tape z b)) (raw q (tape z b))=b := by
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp (writer z b).2.1
  exact Coupler.Copy.literal (rig z) (tape z b) (Nat.le_refl (K h)) (ready z b (K h)) e

theorem invalid (i : Nat) (w : Word) :
    let q := rig z
    let v := tape z b
    let x : Row := fun j => disturb q v (j-q.station+↑(real q v))
    ¬parse (q.sender v) q.width x i (b::w)=true := by
  obtain ⟨u,e⟩ := List.head?_eq_some_iff.mp (writer z b).2.1
  have a := aligned z b
  rw [e,←elapsed0] at a
  exact reject (rig z) (tape z b) b u a i w

theorem dual :
    let q := rig z
    let v := tape z b
    run (disturb q v) (q.tick-real q v) q.origin=(!b) ∧
      (Watched.alarm.eventually (toggle q v) ↔ b=true) :=
  ⟨(critical (rig z) (tape z b) (inside z b).1).trans (congrArg Bool.not (contact z b)),
    (effect (rig z) (tape z b)).trans (by change run (row z b) _ _=true ↔ _; rw [contact])⟩

theorem report :
    Watched.alarm.eventually (code.row (word z b)) ↔ ∃j,Triple (root z b) j := by
  rw [mounted,reports,answer]

theorem result :
    Repetition.Failed (run (code.row (word z b))) 0 ↔
      ∃k,∀j,Triple (root z b) (k+j) ↔ j%40=0 := by
  rw [mounted,clockBreak,recurring]

end Rule30.Copper.Octave
