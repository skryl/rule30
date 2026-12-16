import Rule30.CopperPianoRank

/-! The terminal signature follows every synchronized report. No hypothesis on which launch was observed is necessary. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

theorem config {p : CTS.Program} {x y : CTS.Config p}
    (a : x.phase.val=y.phase.val) (b : x.tape=y.tape) : x=y := by
  have u := Fin.ext a
  cases x
  cases y
  cases u
  cases b
  rfl

variable {P v : Word} {H : Prop} {k : Nat}

private theorem afterOne {p : CTS.Program} {x y : CTS.Config p} (a : x=CTS.next y) (m : Nat) :
    iterateSource CTS.next x m=iterateSource CTS.next y (1+m) := by rw [Code.plus,a];rfl

private theorem nextCycle (a : iterateSource CTS.next (initial P v) (ordinal v k+1)=CTS.next (seed P)) :
    returns P v (k+5) := by
  have r : ordinal v (k+5)=ordinal v k+1+39 := by unfold ordinal rank;omega
  exact (congrArg (iterateSource CTS.next (initial P v)) r).trans
    ((Code.plus _ (ordinal v k+1) 39).trans ((afterOne a 39).trans (Track.Latch.forty P)))

theorem more (h : returns P v k) (i : Nat) : returns P v (k+5*i) := by
  unfold returns at *
  rw [show ordinal v (k+5*i)=ordinal v k+40*i by unfold ordinal rank;omega,Code.plus,h]
  exact Track.Latch.cycle P i

variable (e : Emitter P v H)
include e

theorem exactAfter :
    together P v k ↔ iterateSource CTS.next (initial P v) (ordinal v k+1)=CTS.next (seed P) := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨rfl,b⟩ := (synchronized e k i).mp h
    apply config _ (b.trans (successor_fixed P).symm)
    rw [Track.Latch.Clock.phase e]
    change (ordinal v k+1)%8=1
    have p := phaseZero v k
    omega
  intro h
  refine ⟨_,(synchronized e k (ordinal v k+1)).mpr ⟨rfl,?_⟩⟩
  rw [h,successor_fixed]

theorem sound (h : together P v k) : H :=
  e.explicit.mp ⟨_,Track.Latch.sample P (nextCycle ((exactAfter e).mp h))⟩

theorem sameCycle (h : together P v k) : returns P v (k+5) :=
  nextCycle ((exactAfter e).mp h)

theorem sends (h : returns P v k) : together P v k := by
  apply (exactAfter e).mpr
  unfold returns at h
  rw [Code.plus,h]
  rfl

theorem late (h : H) (n : Nat) : ∃k,n≤k ∧ returns P v k := by
  obtain ⟨j,l⟩ := e.stable h
  have f : iterateSource CTS.next (initial P v) j=seed P := (l 0).1
  have g : j%8=0 := by rw [←Track.Latch.Clock.phase e,f];rfl
  let t := (tape v).length+3+n
  refine ⟨j/8+5*t-((tape v).length+3),by unfold t;omega,?_⟩
  rw [returns,show ordinal v (j/8+5*t-((tape v).length+3))=j+40*t by
    unfold ordinal rank t;omega]
  exact (l t).1

end Rule30.Copper.Piano
