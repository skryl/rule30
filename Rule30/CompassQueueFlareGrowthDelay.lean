import Rule30.CompassQueueFlareGrowthBound
import Rule30.CompassQueueFlareGrowthOrbit
import Rule30.CompassQueueFlareCoupleRun

/-! A full positive-duration simulation on every initial input.
The first data command and the alarm both follow every possible
first marked launch. Neither the data order nor the hold time
requires executing the source program in the encoder. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Delay
open Pulse (Word)
open CTS (next)
open Prefix (alarm)
open Focus.Path (elapsed state)

def scheme : Couple.Scheme target where
  bound := Classify.bound
  commands := Wires.commands
  init := .third
  complete w := (Classify.language w).trans (Wires.choice w).symm
  byBound w h := by
    obtain ⟨i,a,b,_⟩ := Classify.firstBy w h
    exact ⟨i,a,b⟩

def gap (n : Nat) := 1024*2^(3*n+21*Classify.bound n)
def signal (n : Nat) := 21736*(gap n+n)+16

variable (w : Word)

theorem spacing (n : Nat) : scheme.wait n=gap n := by
  change 1024*2^(3*Classify.bound n+3*(n+6*Classify.bound n))=_
  rw [gap,show 3*Classify.bound n+3*(n+6*Classify.bound n)=3*n+21*Classify.bound n by omega]

theorem report : scheme.message w=signal w.length := by
  rw [Couple.Scheme.message,spacing,signal]
  change 21736*(gap w.length+(Wires.commands w).length)+16=_
  rw [Wires.size]

theorem correct : Halts next target.marked (begin w) ↔ alarm.eventually (scheme.code.row w) :=
  scheme.simulation.correct (scheme.initRel w)

theorem observer : alarm.eventually (scheme.code.row w) ↔
    ∃ i,(scheme.clock w).RawReport [6,4,0,0] 3 i 0 := scheme.answer w

theorem moving (i : Nat) (h : Focus.Path.live program w (i+1)) :
    let c := scheme.clock w
    let n := elapsed program w i
    let s := atStep w i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,c.RawMove [6,4,0,0] (c.row n) v ↔ v=t) ∧
        n+t=elapsed program w (i+1) ∧ c.State (next s) (n+t) :=
  Focus.Path.move (scheme.loaded w) (scheme.launched w) h

theorem chronological (h : Halts next target.marked (begin w)) :
    ∃ i<Classify.bound w.length,
      let c := scheme.clock w
      let n := elapsed program w i
      let s := atStep w i
      (∀ j<i,Active (atStep w j)) ∧ target.marked s ∧
      c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧ c.Mark 4 3 (c.row n) ∧
      1024*n<312*gap w.length ∧ 312*gap w.length<signal w.length ∧
      first (scheme.code.row w) (signal w.length) := by
  obtain ⟨i,l,m,a⟩ := Classify.firstBy w h
  have p : Couple.Path target w i := by
    intro j b
    refine ⟨?_,a j b⟩
    intro e
    change target.marked (iterateSource next (begin w) i) at m
    rw [show i=j+(i-j) by omega,Focus.Path.plus] at m
    exact Queue.silent (p:=target) e _ m
  obtain ⟨g,u⟩ := Focus.Path.reaches p.live
  have q : (scheme.clock w).E+elapsed program w i=launch (3*i) (atStep w i).tape := u
  have r : (scheme.clock w).State (atStep w i) (elapsed program w i) := ⟨3*i,g,q⟩
  obtain ⟨d,f⟩ := scheme.beforeData p h
  rw [Couple.Scheme.startData,spacing] at d f
  rw [report] at f
  refine ⟨i,l,p,m,r,((scheme.clock w).parsed q ..).mpr ⟨rfl,rfl⟩,
    ((scheme.clock w).mark (p:=target) r).mp m,d,f,?_⟩
  rw [←report]
  exact scheme.earliest w h

theorem silent (h : ¬Halts next target.marked (begin w)) :
    ∀ t,¬alarm.fires (run (scheme.code.row w) t) :=
  fun t g => h ((correct w).mpr ⟨t,g⟩)

theorem empty : ∀ t,¬alarm.fires (run (scheme.code.row []) t) :=
  silent _ (fun ⟨i,h⟩ => Queue.silent (p:=target) (c:=begin []) rfl i h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Delay
