import Rule30.CompassBellCrestStationScope

/-!
Both trajectories have a common, input-independent cadence. After
times 0 and 396 the gaps have period three. A fixed local decoding
recovers the complete CTS state, including the absorbing empty tape.
The cadence is for the simulation relation only. The stationary
alarm simply reads sites 0 and 1 at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Pulse (Word)
open Example (tri)
open Port.Signal (state steps)

def offset (k : Nat) := if k=0 then 56 else if k=1 then 48 else 24

def beat : Nat → Nat
  | 0 => 0
  | 1 => 396
  | j+2 => 416+104*j+offset (j%3)

theorem spacing (j : Nat) : 76≤beat (j+1)-beat j ∧ beat (j+1)-beat j≤396 := by
  match j with
  | 0 => decide
  | 1 => decide
  | k+2 =>
    rw [show k+2+1=k+1+2 by omega,beat,beat]
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e
    · rw [e,show (k+1)%3=1 by omega];simp [offset];omega
    · rw [e,show (k+1)%3=2 by omega];simp [offset];omega
    rw [e,show (k+1)%3=0 by omega];simp [offset];omega

theorem cadence (j : Nat) : beat (j+2+3)=beat (j+2)+312 := by
  rw [show j+2+3=j+3+2 by omega,beat,beat,show (j+3)%3=j%3 by omega]
  omega

theorem launched (b : Bool) :
    start b=age tri 0 (Example.input b) ∧
    start true+beat 1=age tri 1 (steps tri (Example.input true) 1) ∧
    396<age tri 1 (steps tri (Example.input false) 1)-start false := by
  cases b <;> decide +kernel

def source (b : Bool) (j : Nat) := state tri (Example.input b) j

def actual (b : Bool) (j : Nat) : Nat × Word :=
  ((source b j).phase.val,(source b j).tape)

theorem absorbed (j : Nat) : source true (j+2)=source true 2 := by
  let c := source true 2
  have e : CTS.next c=c := rfl
  change iterateSource CTS.next c j=c
  induction j with
  | zero => rfl
  | succ j ih => rw [iterateSource,e,ih]

private def circuit (b : Bool) (k : Nat) : Nat × Word :=
  if b then (2,[]) else
  if k=0 then (2,[true]) else if k=1 then (0,[true,false]) else (1,[false,true])

private theorem loop (b : Bool) (j : Nat) : actual b (j+2)=circuit b (j%3) := by
  cases b
  · have v := Port.Signal.correspondence tri (Example.input false) (j+2)
    rw [Example.periodic] at v
    have g : (state tri (Example.input false) (j+2)).tape≠[] := by
      rw [v.1,Example.loop]
      split;· simp
      split <;> simp
    rw [actual,source,v.2 g,v.1]
    change ((j+2)%3,Example.loop (j+2))=_
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with e|e|e
    · rw [Example.loop,e,show (j+2)%3=2 by omega];rfl
    · rw [Example.loop,e,show (j+2)%3=0 by omega];rfl
    rw [Example.loop,e,show (j+2)%3=1 by omega];rfl
  rw [actual,absorbed];rfl

private theorem table (b : Bool) (k : Fin 3) :
    let s := record (start b+offset k.val)
    s.decode=circuit b k.val ∧ s.signal=false := by
  dsimp only
  rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 by omega) with e|e|e <;>
    rw [e] <;> cases b <;> decide +kernel

theorem simulation (b : Bool) (j : Nat) :
    let s := look (line b) (beat j)
    s.decode=actual b j ∧ s.signal=(b && decide (j=1)) := by
  match j with
  | 0 => dsimp only;rw [reading];cases b <;> decide +kernel
  | 1 => dsimp only;rw [reading];cases b <;> decide +kernel
  | j+2 =>
    dsimp only
    rw [beat,repeats (u:=offset (j%3)) _ (by omega),reading,loop,
      decide_eq_false (by omega),Bool.and_false]
    exact table b ⟨j%3,by omega⟩

theorem detects (b : Bool) (j : Nat) :
    (look (line b) (beat j)).signal=true ↔ tri.marked (source b j) := by
  rw [(simulation b j).2,Bool.and_eq_true,decide_eq_true_eq]
  cases b
  · apply iff_of_false (by simp)
    exact mt (Port.Signal.marked ..).mpr (Example.quiet j)
  match j with
  | 0 => exact iff_of_false (by simp) (fun h => by have : (0:Nat)=1 := congrArg Fin.val h.1;omega)
  | 1 => exact iff_of_true ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  | j+2 =>
    rw [absorbed]
    exact iff_of_false (by omega) (fun h => by
      have : (none : Option Bool)=some true := h.2
      contradiction)

theorem generated :
    (source true 0).tape=[true] ∧
    tri.prog.rules (source true 0).phase=[true] ∧
    CTS.next (source true 0)=source true 1 ∧
    ¬tri.marked (source true 0) ∧ tri.marked (source true 1) ∧
    (source true 1).tape=[true] ∧ (source true 2).tape=[] := by
  refine ⟨rfl,rfl,rfl,?_,⟨rfl,rfl⟩,rfl,rfl⟩
  intro h
  have : (0:Nat)=1 := congrArg Fin.val h.1
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
