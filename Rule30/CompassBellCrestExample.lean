import Rule30.CompassBellCrest
import Rule30.CookReturn

/-!
Two compact starts of one fixed program. The positive branch writes
the singleton it will report. The other branch runs forever around a
three-state loop. Both use the same receiver. The state at installation
is distinguished by one raw tap. These small starts do not use Drain.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Example
open Pulse (Word)
open Plan (Target)
open Port (master)
open Port.Signal (steps nextWord)

def tri : Target where
  prog := ⟨3,by decide,fun i => if i.val=0 then [true]
    else if i.val=1 then [] else [true,false]⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;dsimp;split;· decide
             split <;> decide

def input (b : Bool) := if b then [true] else [true,false]

def seed (b : Bool) := board 1 [] (input b)

def observe (x : Row) : Reader :=
  ⟨1,[],tri,input (x (Port.tap [] 5)),x⟩

theorem setup (b : Bool) : Ready 1 [] (input b) := by
  have l := (Port.bounds []).2.1
  rw [List.length_nil] at l
  exact ⟨by decide,by omega,by cases b <;> decide⟩

theorem branch (b : Bool) : seed b (Port.tap [] 5)=b := by
  cases b
  · have h := (Port.carry []).earlier (show 5<11 by decide)
    exact ((Port.carry [] 11).2 _ h).trans (Port.tap_zero ..)
  rw [←Bool.not_eq_false]
  exact fun e => (Port.carry [] 5).1 (e.trans (Port.tap_zero ..).symm)

theorem calibrated (b : Bool) :
    observe (seed b)=reader 1 [] tri (input b) := by
  rw [observe,branch]
  rfl

theorem dates :
    tick 1 tri (input true) 0=5120 ∧
    tick 1 tri (input true) 1=1690624 ∧
    tick 1 tri (input false) 0=550912 ∧
    steps tri (input true) 1=[true] ∧
    last tri (input true) 1 ∧ ¬last tri (input true) 0 := by
  unfold last terminal
  decide +kernel

def loop (j : Nat) : Word :=
  if j%3=0 then [true,false] else if j%3=1 then [false,true] else [true]

theorem periodic (j : Nat) : steps tri (input false) j=loop j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [steps,ih]
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with e|e|e
    · have f : (j+1)%3=1 := by omega
      simp [loop,e,f,nextWord,emit,phase,tri]
    · have f : (j+1)%3=2 := by omega
      simp [loop,e,f,nextWord,emit,phase,tri]
    have f : (j+1)%3=0 := by omega
    simp [loop,e,f,nextWord,emit,phase,tri]

theorem quiet (j : Nat) : ¬Bridge.marked tri j (steps tri (input false) j) := by
  rintro ⟨a,b⟩
  have h : j%3=1 := congrArg Fin.val a
  simp [periodic,loop,h] at b

theorem marked (b : Bool) :
    Halts CTS.next tri.marked (CTS.initial tri.prog (input b)) ↔ b=true := by
  cases b
  · refine iff_of_false ?_ (by decide)
    rintro ⟨j,h⟩
    exact quiet j ((Port.Signal.marked ..).mpr h)
  exact iff_of_true ⟨1,(Port.Signal.marked ..).mp ⟨rfl,rfl⟩⟩ rfl

theorem silent (u : Nat) : (observe (seed false)).sounds u=false := by
  have h (j : Nat) : steps tri (input false) j≠[] := by
    rw [periodic,loop]
    split;· simp
    split <;> simp
  have a (j : Nat) : ¬last tri (input false) j := by
    rintro ⟨m,e⟩
    exact quiet j ⟨of_decide_eq_true m,by rw [e];rfl⟩
  rw [calibrated,Reader.sounds]
  simp only [(setup false).noPulse tri h a,Bool.and_false]

def Success (r : Reader) (t : Nat) :=
  let u := time r.post t
  r.post t=distance r.data 11 ∧
  r.sounds u=true ∧ run r.x u (site r.data r.post t)=true ∧
    ∀ i<u, r.sounds i=false

private theorem found (r : Reader) (t : Nat)
    (h : r.flag t=true ∧ ∀ i<t, r.flag i=false)
    (v : r.depth t+1=12) : Success r t := by
  have z := r.first h
  refine ⟨?_,z.1,((r.observed t).mp h.1).2.2.2,z.2⟩
  rw [Reader.post,show r.depth t=11 by omega]

private theorem second (p : Target) (w : Word) (s : Ready 1 [] w)
    (a : steps p w 1≠[]) (b : ¬last p w 0) (f : last p w 1)
    (g : top 1 p w 1=12) (e : tick 1 p w 1=1690624) :
    Success (reader 1 [] p w) 1690624 := by
  have i : ∀ k≤1, steps p w k≠[] := by
    intro k l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact s.input
    exact a
  have h := s.firstPulse p 1 i (fun k l => by rw [show k=0 by omega]; exact b) f
  have v := s.aimed p a (t:=tick 1 p w 1)
    ⟨Nat.le_add_right _ _,fun k l => s.ordered p l⟩
  rw [←e]
  exact found _ _ h (v.1.trans g)

theorem generated : Success (observe (seed true)) 1690624 := by
  rw [calibrated]
  apply second tri (input true) (setup true) _ dates.2.2.2.2.2 dates.2.2.2.2.1 _ dates.2.1
  · decide +kernel
  decide +kernel

theorem common :
    Ruler.frame (seed true) 1690624=Ruler.frame (seed false) 851968 := by
  unfold seed board entry
  rw [←Ruler.add,←Ruler.add]
  rfl

theorem falseContact : passes [] (Ruler.frame (seed false) 851968) (distance [] 11) ∧
    (observe (seed false)).flag 851968=false := by
  have m := (Port.bounds []).2.1
  rw [List.length_nil] at m
  constructor
  · rw [seed,board,entry,←Ruler.add,physical (by omega)]
    decide +kernel
  have h := (observe (seed false)).atTime 851968
  exact h.symm.trans (silent _)

theorem sameWords (m : Cook.Marker) :
    m.eventually (seed true) ↔ m.eventually (seed false) := by
  have r : Cook.Returns (master []) 0 := by
    apply Cook.ofTail (master []) (Port.tap [] 0) 0 416 (by decide)
    intro i hi
    rw [Ruler.origin]
    exact (Port.carry [] 0).2 i hi
  exact m.phases r (Nat.zero_le (cycle (base 1 (input true)))) (Nat.zero_le (cycle (base 1 (input false))))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Example
