import Rule30.CopperGuardLockLoss

/-!
A single stationary finite receiver with a terminal verdict. Its
only input is one site on the same Rule 30 row as the moving
simulation. The comparisons use the fixed eight-rule compiler.
-/
namespace Rule30.Copper.GuardLock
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
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

open Track.Fixed (source)
open GuardBoundary (position turn)

def encoding := code source (fun v => tape (v.count true) (v.count false))
  (fun v => position (v.count true) (v.count false))
  (fun v => GuardBoundary.command (v.count true) (v.count false))

variable (x y : Nat)
def index := GuardBoundary.command x y
def row := encoding.row (pairCode x y)
def offset := startup source (index x y)
def dateAt (k : Nat) := offset x y+atTime x y k
def image (k : Nat) (F : Film) := atCommand source (tape x y) (position x y) (index x y) k F

theorem installed : row x y=initial source (tape x y) (position x y) (index x y) := by
  rw [row,encoding,encoded]
  simp [index,pairCode,List.count_append,List.count_replicate]

theorem transferred : run (row x y) (offset x y)=GuardBoundary.row x y := by
  rw [installed,offset,aligned,GuardBoundary.installed]

theorem parsed {k : Nat} (h : active x y k) (j : Nat) (v : Word) :
    parse (reader x y) (raw source).length (image x y k (actual (row x y))) j v=true ↔
      k=j ∧ v=(queue x y k).tape := by
  rw [image,installed,runAt]
  exact (Queue.Binary.parsed (reader x y) (Queue.Binary.reaches (c:=reader x y) rfl h).2.1
    (Queue.Binary.reaches (c:=reader x y) rfl h).2.2 _ _)

theorem moved {k : Nat} (h : active x y (k+1)) :
    ∃d,0<d ∧ (∀n,Move (reader x y) (Queue.Fast.shape source)
      (image x y k (actual (row x y))) n ↔ n=d) ∧
      dateAt x y (k+1)=dateAt x y k+scale source*d := by
  rw [image,installed,runAt,←GuardChime.actual _ _ (reference y)]
  obtain ⟨d,l,a,v⟩ := GuardChime.command source _ (reference y) h
  refine ⟨d,l,a,?_⟩
  rw [dateAt,dateAt,atTime,atTime,v,Nat.add_assoc]

theorem response (h : y<x) : Fires source (actual (row x y)) := by
  obtain ⟨k,_,a⟩ := GuardBoundary.openPort x y h
  obtain ⟨l,d,f,r⟩ := GuardBoundary.afterGeneration x y h
  have u := strictly source _ (GuardBoundary.presentNext x y) l
  rw [installed]
  apply (lightSide f a _).2
  unfold GuardBoundary.issue atTime at r
  omega

theorem exact : Fires source (actual (row x y)) ↔
    Halts CTS.next CTS.halted (CTS.initial source (tape x y)) := by
  rw [show Halts CTS.next CTS.halted (CTS.initial source (tape x y)) ↔ y<x from
        (Track.Fixed.correct GuardChime.compare (GuardChime.start x y)).trans (outcome x y)]
  refine ⟨fun z => Nat.lt_of_not_ge ?_,response _ _⟩
  intro l
  rw [installed] at z
  exact darkSide _ _ _ (GuardBoundary.close x y l) z

theorem quiet (h : x≤y) :
    ¬Fires source (actual (row x y)) ∧ (∀k,active x y k) ∧
      (∀b,∃j,∀k≥j,b<(queue x y k).tape.length) := by
  rw [installed]
  exact ⟨darkSide _ _ _ (GuardBoundary.close x y h),(GuardChime.escaping x y h).2⟩

end Rule30.Copper.GuardLock
