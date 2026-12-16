import Rule30.CopperRefrainMove

/-! The same installed orbit and ordinary moving frame. No start delay or change to previously calibrated commands. Every later rank now carries the literal source head. -/
namespace Rule30.Copper.Refrain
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

open Chant (reader)
variable (q : Socket) (u : Word)

def date (j : Nat) := q.period*instant (reader q u) q.prog u j
def film (t : Nat) : Row := fun i => frame (Chant.board q u) t (i-Chant.base q)
def site (j : Nat) := (reader q u).tap (j+1)-Chant.base q+↑(date q u j)

theorem trace (s : Nat) : film q u (q.period*s)=(reader q u).row s :=
  funext (Chant.physical q u _)

theorem elapsed (j : Nat) : date q u j=q.time u j+q.period*slack (reader q u) j := by
  rw [date,instant,Nat.mul_add]
  rfl

theorem fixed {j : Nat} (l : j≤q.command) (a : live q.prog u (j+1)) :
    date q u j=q.time u j := by
  rw [elapsed,zero _ j,Nat.mul_zero,Nat.add_zero]
  intro i w
  have g : live q.prog u (i+1) := fun k h => a k (by omega)
  have z := Chant.literal q u (Nat.le_trans w l) g
  obtain ⟨b,v,h⟩ : ∃b v,(state q.prog u i).tape=b::v := by
    cases e : (state q.prog u i).tape with
    | nil => exact False.elim (g i (by omega) e)
    | cons b v => exact ⟨b,v,rfl⟩
  have p := (Queue.Binary.reaches (p:=q.prog) (c:=reader q u) (w:=u) (k:=i)
      rfl (fun k d => g k (by omega))).2.1
  rw [h] at p
  change (state q.prog u i).tape.head?=some
    (Chant.moving q u i ((reader q u).tap (i+1))) at z
  rw [h,Chant.actual] at z
  have d : (reader q u).row (q.strobe u i) ((reader q u).tap (i+1))=b :=
    (Option.some.inj z).symm
  have t := (origin (reader q u) p).symm.trans d
  cases f : pin (reader q u) i
  · rw [f] at t
    cases b <;> contradiction
  rfl

theorem head (j : Nat) (g : live q.prog u (j+1)) :
    (state q.prog u j).tape.head?=some (run (Chant.board q u) (date q u j) (site q u j)) := by
  change _=some (film q u (date q u j) ((reader q u).tap (j+1)))
  rw [date,trace]
  have e := (Queue.Binary.reaches (p:=q.prog) (c:=reader q u) (w:=u) (k:=j)
      rfl (fun i l => g i (by omega))).2.1
  cases h : (state q.prog u j).tape with
  | nil => exact False.elim (g j (by omega) h)
  | cons b w =>
    rw [h] at e
    exact congrArg some (raw _ e).symm

theorem actual (j : Nat) (g : live q.prog u (j+1)) :
    let c := reader q u
    let y := film q u (date q u j)
    (∀i v,accepts c q.width y i v=true ↔ j=i ∧ v=(state q.prog u j).tape) ∧
      ∃d,0<d ∧ (∀w,Step c (shape q.prog) y w ↔ w=d) ∧
        date q u j+q.period*d=date q u (j+1) := by
  dsimp only
  rw [date,trace]
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (p:=q.prog) (c:=reader q u) (w:=u) (k:=j)
    rfl (fun i h => g i (by omega))
  obtain ⟨d,a,h,r⟩ := advance _ (Chant.loaded q u) rfl g
  exact ⟨parsed _ e l,d,a,h,by rw [←Nat.mul_add,r];rfl⟩

end Rule30.Copper.Refrain
