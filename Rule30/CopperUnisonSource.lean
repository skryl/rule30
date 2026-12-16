import Rule30.CopperChantResult

/-! Two fixed productive inputs for every eight-phase Latch table. Both enter their own 40- or 48-step regeneration cycle before the selected command. -/
namespace Rule30.Copper.Unison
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
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def tape (b : Bool) : Word := if b then [true,false,true,false] else [true,false]
def root (P : Word) (b : Bool) := CTS.initial (program P) (tape b)
def now (P : Word) (b : Bool) (j : Nat) := state (program P) (tape b) j
def spec (b : Bool) (j : Nat) := now [] b j
def low : Word := [false,false,false,false,false,false,true,false,false,false,false,false]
def K (n : Nat) := 26+240*(n+1)
def turns (n : Nat) := 6*(n+1)

private theorem cycle48 :
    (spec false 50).tape=(spec false 2).tape ∧ (spec false 50).phase=(spec false 2).phase ∧
    (spec false 26).tape=low ∧
    (spec true 16).tape=(Track.Latch.seed []).tape ∧
    (spec true 16).phase=(Track.Latch.seed []).phase :=
  by decide +kernel

set_option maxHeartbeats 4500000 in
private theorem independent :
    ∀i : Fin 50,(spec false i.val).tape.head?=some true →
      (spec false i.val).phase.val≠5 := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem startup :
    ∀i : Fin 16,(spec true i.val).tape.head?=some true →
      (spec true i.val).phase.val≠5 := by decide +kernel

variable (P : Word)

theorem same (b : Bool) (j : Nat) (h : j≤if b then 16 else 50) :
    now P b j=Chant.lift P (spec b j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have a : (spec b j).tape.head?=some true → (spec b j).phase.val≠5 := by
      cases b
      · exact independent ⟨j,h⟩
      exact startup ⟨j,h⟩
    have z : now P b j=Chant.lift P (spec b j) := ih (Nat.le_trans (Nat.le_succ _) h)
    change iterateSource CTS.next (root P b) (j+1)=
      Chant.lift P (iterateSource CTS.next (root [] b) (j+1))
    rw [plus,plus (root [] b) j 1]
    exact (congrArg CTS.next z).trans (Chant.stableStep P _ a)

theorem begins : now P true 16=Track.Latch.seed P := by
  rw [same _ _ _ (by decide),Chant.lift,cycle48.2.2.2.1,cycle48.2.2.2.2]
  rfl

theorem rest : now P false 50=now P false 2 := by
  rw [same _ _ _ (by decide),same _ _ _ (by decide),Chant.lift,Chant.lift,cycle48.1,cycle48.2.1]

theorem lowAt : (now P false 26).tape=low := by
  rw [same _ _ _ (by decide)]
  exact cycle48.2.2.1

theorem positive (j : Nat) : now P true (16+40*j)=Track.Latch.seed P := by
  have a : iterateSource CTS.next (root P true) 16=Track.Latch.seed P := begins P
  change iterateSource CTS.next (root P true) _=_
  rw [plus,a,Track.Latch.cycle]

theorem negative (j : Nat) : now P false (2+48*j)=now P false 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,now,state,plus]
    unfold now state at ih
    rw [ih,←plus]
    exact rest P

theorem liveAll (b : Bool) (j : Nat) : live (program P) (tape b) j := by
  intro i a e
  cases b
  · have t : now P false (2+48*j)=now P false i := by
      conv => lhs;rw [now,state,show 2+48*j=i+(2+48*j-i) by omega,plus]
      exact Siren.freeze (c:=now P false i) e _
    have h := congrArg CTS.Config.tape ((negative P j).symm.trans t)
    exact List.cons_ne_nil _ _ (h.trans e)
  have t : now P true (16+40*j)=now P true i := by
    conv => lhs;rw [now,state,show 16+40*j=i+(16+40*j-i) by omega,plus]
    exact Siren.freeze (c:=now P true i) e _
  have h := congrArg CTS.Config.tape ((positive P j).symm.trans t)
  exact List.cons_ne_nil _ _ (h.trans e)

end Rule30.Copper.Unison
