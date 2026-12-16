import Rule30.PentaMatchAlarm

namespace Rule30.Penta.Match
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000

open Queue.Flare

/-- All four head reads survive on the same alarm-equipped row. -/
theorem preserved (b : Bool) (i : Fin 4) :
    run (installed b) (epoch b i.val) (site b i.val+Pin.shift 129888 129849)=
      (tape b i.val).head?.getD false := by
  rw [installed,Pin.original]
  · exact sample b i
  have : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
  unfold site;omega

theorem writes (b : Bool) (i : Fin 2) :
    run (installed b) 64352 (-↑(dist (2+i.val))+64352+Pin.shift 129888 129849)=
      value b (2+i.val) := by
  have a : dist (2+i.val)≤39 :=
    (show ∀j : Fin 2,dist (2+j.val)≤39 by decide) i
  rw [installed,Pin.original _ _ _ _ _ (by omega),actual]
  have f := Veil.measured q 2 (phase b) 2 2 i.val (by decide) i.isLt
  let j : Fin 4 := ⟨2+i.val,by omega⟩
  have g : Veil.mask q 2 (phase b) (2+i.val)=value b (2+i.val) := masks b j
  have t : q.tap (Veil.rank (2+i.val))= -↑(dist (2+i.val)) := taps j
  rw [g,Veil.key_literal,t,stepSize,show 32*Veil.due 2 2 2=64352 by decide +kernel] at f
  exact f


/-- Even given the raw command number, table, phase of the cyclic
program and input length, the current opening date does not suffice. -/
theorem noDate (f : Nat → Bool) :
    ¬∀b, f (Veil.whenAt program q (input b) 3)=run (raw b) 97120 97081 := by
  intro h
  have d (b : Bool) : Veil.whenAt program q (input b) 3=2523 := date b 3
  have a := h false
  have c := h true
  rw [d,same] at a c
  rw [a] at c
  contradiction

end Rule30.Penta.Match
