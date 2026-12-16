import Rule30.CopperGuardBoundaryGeometry

/-!
A stationary clock reports exactly when the first generated string
contains and invokes the selected phase-two write. The write is
genuine on the moving parse and the head is observed at its real
launch. The same restricted family also halts exactly on that event.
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
open GuardPier (Alarm Sounds span FirstAlarm)

def encoding := GuardPier.code source (fun v => tape (v.count true) (v.count false))
  (fun v => position (v.count true) (v.count false))

variable (x y : Nat)

def row := encoding.row (pairCode x y)
def issue := atTime x y (command x y)
def port := GuardPier.pin source (tape x y) (position x y) (command x y)
def test := Copper.flip (run (row x y) (issue x y)) (port x y)
def check : Row := fun r =>
  test x y (GuardPier.place source (tape x y) (position x y) (issue x y) r)

theorem installed : row x y=GuardPier.load source (age 0 (tape x y)) (position x y) := by
  rw [row,encoding,GuardPier.encoded]
  simp [pairCode,List.count_append,List.count_replicate]

theorem contact : Sounds source (row x y) ↔ Invocation x y := by
  rw [installed,criterion]
  constructor
  · exact fun e => Nat.lt_of_not_ge (fun l => GuardPier.silence _ (close x y l) _ e)
  intro h
  obtain ⟨d,g⟩ := arrival x y h
  exact ⟨_,g.first.1⟩

theorem exact :
    (∃t,GuardPier.alert source (GuardPier.strip source (run (row x y) t))=true) ↔
      Halts CTS.next CTS.halted (CTS.initial source (tape x y)) :=
  (GuardPier.continuously _ _).trans ((contact x y).trans ((criterion x y).trans
    ((outcome x y).symm.trans (Track.Fixed.correct compare (start x y)).symm)))

theorem generatedHead (h : y<x) :
    (tape x y).length<command x y ∧ active x y (command x y+1) ∧
      (queue x y (command x y)).phase.val=2 ∧
      (queue x y (command x y)).tape.head?=some true ∧
      run (row x y) (issue x y) (port x y)=GuardPrompt.basis source (command x y) := by
  obtain ⟨⟨a,b,_⟩,_,r,_⟩ := hit x y h
  refine ⟨by unfold command;omega,a,r,b,?_⟩
  rw [installed]
  exact (GuardPier.face source (tape x y) (position x y) (command x y) a).mpr b

theorem rejected (h : y<x) (k : Nat) (v : Word) :
    ¬parse (reader x y) (raw source).length (check x y) k (true::v)=true := by
  unfold check
  rw [test,installed]
  exact GuardPier.noHigh (position x y) (hit x y h).1 k v

theorem trial (h : y<x) :
    ∃d, span source≤d ∧ port x y+↑d=0 ∧
      FirstAlarm source (row x y) (issue x y+d) ∧
      (∀s<d,run (test x y) s 0=run (run (row x y) (issue x y)) s 0) ∧
      run (test x y) d 0≠run (run (row x y) (issue x y)) d 0 ∧
      (∀s≤d,¬Alarm source (test x y) s) := by
  obtain ⟨d,g⟩ := arrival x y h
  rw [test,installed]
  exact ⟨d,g.long,g.cross,g.first,g.before,g.reversed,g.veto⟩

theorem escapes (h : x≤y) :
    20*(data x y).length<command x y ∧ (∀t,¬Alarm source (row x y) t) ∧
      (∀k,active x y k) ∧ (∀b,∃j,∀k≥j,b<(queue x y k).tape.length) := by
  have l := absent h
  refine ⟨?_,fun t e => Nat.not_lt.mpr h ((criterion x y).mp
    ((contact x y).mp ⟨t,e⟩)),(escaping x y h).2⟩
  rw [command,records]
  omega

theorem many (n : Nat) :
    ∃x y, Invocation x y ∧ Sounds source (row x y) ∧
      ∀i<n,∃j, (tape x y).length+24*i+2≤j ∧ j≤(tape x y).length+24*i+3 ∧
        j<command x y ∧ ∃a, (a=2 ∨ a=3) ∧
          Track.Fires (CTS.initial source (tape x y)) a j := by
  let y := 16*n
  let x := y+1
  have h : y<x := Nat.lt_succ_self _
  have a := (criterion x y).mpr h
  refine ⟨x,y,a,(contact x y).mpr a,?_⟩
  intro i l
  have r := GuardPrompt.many y y
  rw [records] at r
  have e := fromReference y
  exact earlier _ _ h i (by unfold y at *;omega)

end Rule30.Copper.GuardBoundary
