import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverFastBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One raw Rule 30 cell computes the given Boolean formula.
Each command has an individual input site on the finite seed
and every other cell is a signed projection or constant.
The elapsed time and spatial extent are singly exponential
in the length of the Barrington command stream.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

namespace Fast

open Rule30.Two.Barrington (Pin Script)
open Rule30.Pulse.Five (Formula)
open Rule30.Two
variable {α : Type}

theorem physical (w : List Bool) :
    Rule30.run (board w) (time w.length) (place w.length)=decide (result (w++[false]) 2≠0) := by
  let x := Machine.Fixed.supply 0 false (program w)
  obtain ⟨m,d⟩ := Machine.Fixed.start 0 false (program w)
  have u : LiveState x 16 2 := ⟨m.pulses,m.mark⟩
  obtain ⟨h,a⟩ := execute 0 w (by decide) u d
  have y := (tripleRun (by omega) h a).1
  rw [←steps_add,Nat.add_assoc] at y
  have e := test (by omega : 2≤16+budget w.length) y
  have r : ∀i<16+budget w.length,seed w i=x i := by
    intro i l
    unfold x
    rw [seed,Machine.Fixed.supply,Machine.Fixed.supply,Rec.concat,Rec.concat]
    split
    · rfl
    rw [Machine.Fixed.preload,Machine.Fixed.preload,tape,Rec.concat,if_pos (by omega)]
  have q := Machine.Fixed.tickSame r (time w.length) (15+budget w.length) (by omega)
  rw [show 16+budget w.length-1=15+budget w.length by omega] at e
  rw [←run_eq] at q
  rw [join]
  simpa only [atTime,Cascade.frame,Int.zero_add,board,place] using q.trans e

def script (f : Formula α) : Script α :=
  .low :: .high :: ((Barrington.script f).flatMap Boolean.block)

def initial (f : Formula α) (v : α → Bool) := board ((script f).map (Barrington.read v))

theorem computed (f : Formula α) (v : α → Bool) :
    Rule30.run (initial f v) (time (script f).length) (place (script f).length)=f.eval v := by
  have h := physical ((script f).map (Barrington.read v))
  rw [List.length_map] at h
  have a : (script f).map (Barrington.read v)++[false]=Boolean.program f v := by
    simp [script,Boolean.program,Boolean.script,Barrington.read]
  rw [initial,h,a,Boolean.computed]
  cases f.eval v <;> rfl

theorem bound (f : Formula α) :
    (script f).length=2+11*(Barrington.script f).length ∧
    9*time (script f).length+696=6960*10^(script f).length ∧
    budget (script f).length≤2*time (script f).length := by
  have a := Boolean.size f
  have b : Boolean.script f=script f++[.low] := rfl
  rw [b,List.length_append,show ([.low] : Script α).length=1 from rfl] at a
  obtain ⟨q,l⟩ := schedule 0 (script f).length
  unfold time budget
  omega

theorem literal (f : Formula α) (p : Int) :
    ∃a : Pin α,∃b : Bool,∀v,initial f v p=(b ^^ Barrington.read v a) := signed _ _

theorem blanks (f : Formula α) (v : α → Bool) (p : Int)
    (l : p≤ -↑(16+budget (script f).length:Nat) ∨ 0<p) : initial f v p=false :=
  outside _ p (by simpa using l)

theorem commandSites (f : Formula α) (v : α → Bool) :
    (sites (script f).length).map (initial f v)=(script f).map (Barrington.read v) := by
  have h := installed ((script f).map (Barrington.read v))
  rw [List.length_map] at h
  exact h

end Fast

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
