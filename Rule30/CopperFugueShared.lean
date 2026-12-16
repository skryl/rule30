import Rule30.CopperFugueDelivery

/-! A single raw AND-bit intervention silences the station forever and rules out every terminal or later tape at its old launch. This is a shared causal input proof, not a claim that the moving tape generated the station field. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {x : Ticket} {H : Prop}

theorem near {u : Word} (a : accepted P u x) :
    (install P u x).d=pin P u x-10+43 := by
  have f := (equality P u x).mpr a
  change edge P u x=_
  rw [edge,pin,f,Nat.max_self,Nat.min_self,Loom.contact]
  omega

variable (e : Emitter P v H)
include e

theorem removed (a : accepted P (Weave.input v) x) (l : 43≤rank x)
    (i : Nat) (h : rank x≤i) (m : Nat) (w : Word) :
    let u := Weave.input v
    let q := install P u x
    ¬parse q.runner m (q.sample (moment P u x+10) (pin P u x) i) i w=true := by
  let q := install P (Weave.input v) x
  have g : moment P (Weave.input v) x+10<q.visit i := by
    have z := (during e a (by unfold rank at l;omega)).1
    rcases Nat.eq_or_lt_of_le h with rfl|t
    · exact z
    exact Nat.lt_trans z (q.rising i _ (real e _) t)
  have b := near a
  dsimp only
  rw [←delay]
  apply Seal.Layout.afterStage _ _ _ _ (real e _) (by rw [delay];exact Nat.le_of_lt g)
  · omega
  omega

theorem genuine (a : accepted P (Weave.input v) x) :
    let q := install P (Weave.input v) x
    parse q.runner (Queue.Fast.raw (table P)).length (frame q.board (q.visit (rank x)))
      (rank x) terminal=true := by
  apply ((progress e x (rank x)).1 _ _).mpr
  rw [((exactAlarm e x).mp ((decision _ _ _).mpr a)).2]
  exact ⟨rfl,rfl⟩

theorem broad (s : 256≤(Weave.input v).length) (h : fires (board P (Weave.input v) x)) :
    let u := Weave.input v
    let q := install P u x
    run q.board (moment P u x+10) (pin P u x)=true ∧
    Quiet (trial P u x) ∧
    Mill.First (double (trace q.board 2)) (deadlineAt P u x) ∧
    moment P u x+10<q.visit (rank x) ∧
    q.visit (rank x)+1<deadlineAt P u x ∧ deadlineAt P u x<q.visit (rank x+1) ∧
    parse q.runner (Queue.Fast.raw q.p).length (frame q.board (q.visit (rank x)))
      (rank x) terminal=true ∧
    ∀i≥rank x,∀m w,¬parse q.runner m (q.sample (moment P u x+10) (pin P u x) i) i w=true := by
  have a := (decision _ _ _).mp h
  have l := deep a s
  have d := during e a (by unfold rank at l;omega)
  exact ⟨(causation _ _ _).1.mpr h,(hot a).2,(hot a).1.first,d.1,d.2.1,d.2.2,
    genuine e a,removed e a (by omega)⟩

end Rule30.Copper.Fugue
