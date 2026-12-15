import Rule30.QuickStopBeatSource

/-! The first delivery to the Queue doubles as the next writer.
Both its command and the terminal 100 are in phase with the
oscillator. The alternative program produces a 101 instead. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Mode
open Ruler (frame)

variable (s : Mode) {i : Nat}

def Parsed (s : Mode) (i t : Nat) (w : Word) :=
  tick s i=t ∧ (current s i).tape=w ∧
    ∀ j v,Binary.parse (clock s) 4 (frame (start s) t) j v=true ↔ i=j ∧ v=w

def Moves (s : Mode) (t u : Nat) :=
  t<u ∧ ∀ d,Binary.Move (clock s) [1,3] (frame (start s) t) d ↔ u=t+2*d

theorem parse (h : Flare.Focus.Path.live (program s) (tape s) i) :
    Parsed s i (tick s i) (current s i).tape := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=clock s) rfl h
  refine ⟨rfl,rfl,?_⟩
  rw [tick,←actual]
  exact Binary.parsed _ e l

theorem commands (h : Flare.Focus.Path.live (program s) (tape s) (i+1)) :
    Moves s (tick s i) (tick s (i+1)) := by
  obtain ⟨_,_,t,l,r,y,_⟩ := Binary.move (loaded s) rfl h
  rw [Moves,tick,tick,←actual,←y]
  exact ⟨by omega,fun d => (r d).trans (by omega)⟩

private theorem below (h : s≠zero) (v : i≤2) :
    Flare.Focus.Path.live (program s) (tape s) i := by
  intro j l
  change ¬CTS.halted (current s j)
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;>
    cases s <;> first | exact False.elim (h rfl) | exact fun e => List.cons_ne_nil _ _ e

theorem aligned :
    Parsed active 0 4 [true] ∧ Moves active 4 22 ∧
    Parsed active 1 22 [true] ∧ Moves active 22 154 ∧
    Parsed active 2 154 [true,false,false] ∧ 22=11*2 ∧ 154=11*14 :=
  ⟨parse _ (below _ (by decide) (i:=0) (by decide)),
    commands _ (below _ (by decide) (i:=1) (by decide)),
    parse _ (below _ (by decide) (i:=1) (by decide)),
    commands _ (below _ (by decide) (i:=2) (by decide)),
    parse _ (below _ (by decide) (i:=2) (by decide)),rfl,rfl⟩

theorem alternative :
    Parsed loop 0 4 [true] ∧ Moves loop 4 22 ∧
    Parsed loop 1 22 [true] ∧ Moves loop 22 218 ∧
    Parsed loop 2 218 [true,false,true] :=
  ⟨parse _ (below _ (by decide) (i:=0) (by decide)),
    commands _ (below _ (by decide) (i:=1) (by decide)),
    parse _ (below _ (by decide) (i:=1) (by decide)),
    commands _ (below _ (by decide) (i:=2) (by decide)),
    parse _ (below _ (by decide) (i:=2) (by decide))⟩

theorem exhausted :
    Parsed zero 0 4 [false] ∧ Moves zero 4 10 ∧ Parsed zero 1 10 [] := by
  have h : Flare.Focus.Path.live (program zero) (tape zero) 1 := by
    intro j g
    rw [show j=0 by omega]
    exact fun e => List.cons_ne_nil _ _ e
  exact ⟨parse _ (i:=0) (fun _ g => by omega),commands _ h,parse _ h⟩

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem delivery :
    run (start active) 4 77=true ∧ run (start active) 22 93=true ∧
    run (start active) 154 224=true ∧
    run (start active) 154 220=false ∧ run (start active) 154 219=false := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ((upper active).run 4 32).trans (by decide)
  · exact ((upper active).run 22 30).trans (by decide +kernel)
  · exact ((upper active).run 154 29).trans (by decide +kernel)
  · exact ((upper active).run 154 25).trans (by decide +kernel)
  exact ((upper active).run 154 24).trans (by decide +kernel)

theorem other :
    (clock loop).tap 1=75 ∧ (clock loop).tap 2=73 ∧
    run (start loop) 4 79=true ∧ run (start loop) 22 95=false ∧
    run (start loop) 22 93=true := by
  let c := base loop
  simp only [clock,laterTap]
  refine ⟨c.locate ((upper loop).higher 34) 1 ?_,c.locate ((upper loop).higher 32) 2 ?_,
    ((upper loop).run 4 34).trans (by decide),((upper loop).run 22 32).trans (by decide +kernel),
    ((upper loop).run 22 30).trans (by decide +kernel)⟩
  all_goals rw [show c.P=2 from rfl];decide +kernel

end Rule30.Quick.Stop.Free.Port.Beat
