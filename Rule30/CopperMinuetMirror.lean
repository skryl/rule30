import Rule30.CopperMinuetScript

/-! A real phase-four half cycle has precisely the same head age as a phase-zero return. The same width-only installation and launch schedule accept either one, including the first qualifying half. -/
namespace Rule30.Copper.Minuet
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
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Bellows (terminal)
open Track.Mirror (tape)
open Track.Latch (seed)

def Ready (x y j : Nat) := Half Verse.P
  (Track.Latch.Script.word Track.Mirror.program (Track.Mirror.start x y)) j

variable {x y j : Nat}

theorem initiated (h : Ready x y j) :
    terminal x y j ∨ terminal x y (j+20) := by
  obtain ⟨p,e⟩ := h
  cases p
  · exact .inl e
  refine .inr ?_
  change iterateSource CTS.next (Scale.initial x y) j=
    Weave.start (Track.Latch.machine Verse.P).compile (true,[false]) at e
  rw [terminal,Code.plus,e]
  exact Track.Latch.half Verse.P true

theorem active (h : Ready x y j) : x≤y := by
  rcases initiated h with f|f
  · exact Bellows.positive f
  exact Bellows.positive f

private theorem later {P : Word} {s : CTS.Config (Chant.program P)}
    {i j : Nat} (h : iterateSource CTS.next s j=seed P) (d : i<j)
    (w : 28<(iterateSource CTS.next s i).tape.length) : i+20<j := by
  have b := Track.Origin.count_bound (iterateSource CTS.next s i) (j-i)
  rw [←Code.plus,Nat.add_sub_of_le (by omega),h,show (seed P).tape.length=8 from rfl] at b
  omega

private theorem long (a b : Nat) : 28<Forte.length a b := by
  have z : 1≤Verse.atY := by decide +kernel
  unfold Forte.length Forte.extent Forte.cursor Forte.number Verse.index
  omega

theorem early (h : Ready x y j) : (Forte.rig x y).command+7<j := by
  rcases initiated h with f|f
  · exact Bellows.later f
  have w : 28<(iterateSource CTS.next (Scale.initial x y) ((Forte.rig x y).command+7)).tape.length :=
    Nat.lt_of_lt_of_eq (long _ _) (Forte.joint x y).2.composing.now.symm
  have a := later (P:=Verse.P) f (Bellows.later f) w
  omega

theorem slot (h : Ready x y j) : (Aria.rig j x y).command=j := by
  have l := early h
  rw [Forte.setup] at l
  change Verse.chosen (min x y) (max x y)+7<j at l
  exact Nat.max_eq_right (by omega)

theorem reserve (h : Ready x y j) : age 0 (tape x y)≤2^j :=
  Nat.le_trans (Refrain.startAge x y) (Nat.pow_le_pow_right (by decide)
    (by have := early h;omega))

theorem scheduled (h : Ready x y j) :
    (Aria.rig j x y).elapsed+age 0 (tape x y)=521*2^j := by
  have g := active h
  have a := slot h
  change Aria.target j (min x y) (max x y)=j at a
  have z := reserve h
  change 521*2^Aria.target j (min x y) (max x y)-Verse.number (min x y) (max x y) true+_=_
  rw [a,Nat.min_eq_left g,Nat.max_eq_right g]
  change 521*2^j-age 0 (tape x y)+age 0 (tape x y)=_
  omega

theorem size (h : Ready x y j) :
    (iterateSource CTS.next (Scale.initial x y) j).tape=Aria.singleton := by
  obtain ⟨p,h⟩ := h
  exact congrArg CTS.Config.tape h

theorem launch (h : Ready x y j) : Aria.date j x y j=(Aria.rig j x y).tick := by
  have g := slot h
  have z := (Aria.supplies j x y).trans (decide_eq_true (active h))
  rw [Aria.installed] at z
  have d := Aria.returnTime (Aria.rig j x y) (Aria.delta j x y) (tape x y)
    (by have := Aria.large j x y;omega) (Aria.adjusted j x y) z
    (by rw [g];exact scheduled h) (by rw [g];exact reserve h)
    (by rw [g];exact size h)
  rw [g] at d
  exact d

end Rule30.Copper.Minuet
