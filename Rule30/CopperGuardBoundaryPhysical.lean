import Rule30.CopperGuardBoundaryWrites

/-!
One installed orbit with a genuine phase-two dequeue, arbitrarily
many previous and later generated writes, and a first alarm
vetoed by a launch edit. The test width is fixed for the table.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track.Fixed (source)
open GuardPier (Alarm FirstAlarm span)

variable (x y : Nat)

def seen (k : Nat) : Row := fun r =>
  run (row x y) (atTime x y k) (GuardPier.place source (tape x y) (position x y) (atTime x y k) r)

theorem trace {k : Nat} (a : active x y k) (l : Nat) (v : Word) :
    parse (reader x y) (raw source).length (seen x y k) l v=true ↔
      k=l ∧ v=(queue x y k).tape := by
  unfold seen
  rw [installed]
  exact GuardPier.parses source (tape x y) (position x y) a _ _

theorem successive {k : Nat} (a : active x y (k+1)) :
    ∃d,0<d ∧ (∀n,Move (reader x y) (Queue.Fast.shape source) (seen x y k) n ↔ n=d) ∧
      atTime x y (k+1)=atTime x y k+scale source*d := by
  unfold seen
  rw [installed]
  exact GuardPier.advance source (tape x y) (position x y) (j:=k) a

def VisibleWrite (k : Nat) := Write x y k ∧
    run (row x y) (atTime x y k) (GuardPier.pin source (tape x y) (position x y) k)=
      GuardPrompt.basis source k

theorem physical {k : Nat} (w : Write x y k) : VisibleWrite x y k := by
  refine ⟨w,?_⟩
  obtain ⟨h,b,v,_,e,_⟩ := w
  rw [installed]
  apply (GuardPier.face source (tape x y) (position x y) k h).mpr
  change (queue x y k).tape.head?=some true
  rw [e]
  rfl

def Surrounds (n : Nat) := ∀i<n,
    (∃j,(tape x y).length+24*i+2≤j ∧ j≤(tape x y).length+24*i+3 ∧
      j<command x y ∧ VisibleWrite x y j) ∧
    (∃j,command x y+24*(i+1)≤j ∧ j≤command x y+24*(i+1)+1 ∧
      j<turn x y ∧ VisibleWrite x y j)

theorem surrounds (h : y<x) (n : Nat) (l : 2*n≤slot y) : Surrounds x y n := by
  intro i a
  obtain ⟨⟨j,b,c,d,e⟩,⟨k,r,s,t,g⟩⟩ := both x y h i (by omega)
  exact ⟨⟨j,b,c,d,physical _ _ e⟩,⟨k,r,s,t,physical _ _ g⟩⟩

theorem family (n : Nat) :
    ∃x y d, Surrounds x y n ∧ VisibleWrite x y (command x y) ∧
      atTime x y (turn x y)+span source≤issue x y+d ∧
      FirstAlarm source (row x y) (issue x y+d) ∧
      (∀s≤d,¬Alarm source (test x y) s) := by
  let y := 16*n
  let x := y+1
  have h : y<x := Nat.lt_succ_self _
  have r := GuardPrompt.many y y
  rw [records] at r
  have e := fromReference y
  obtain ⟨_,d,f,a⟩ := afterGeneration x y h
  obtain ⟨_,g,l,_,_⟩ := generatedHead x y h
  obtain ⟨v,b,c⟩ := chosen x y h
  refine ⟨x,y,d,surrounds _ _ h n (by unfold y at *;omega),
    physical _ _ ⟨g,false,v,l,b,c⟩,a,?_⟩
  rw [test,installed]
  exact ⟨f.first,f.veto⟩

end Rule30.Copper.GuardBoundary
