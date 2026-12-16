import Rule30.MovingReelRecastCommand

/-!
A selected bit and all of its neighboring commands. The source is
the actual eight-phase compilation, for arbitrary legal activations.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Coupler.Beacon (cell Pass bit Fires commandAt fired)

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u v : Word} {h i : Nat}

structure Passage (w : List α) (u : Word) (h : Nat) (v : Word) : Prop where
  pass : Pass a c w u h v
  active : Active u (cell a) h v (bit c w)
  signal : Fires (a.program c) u (commandAt a (a.program c) u (h+1)) (contact u (cell a) h 3)
  alarm : Gauge.heard (row u (cell a)) (143*h+163) (kind c w=.halt)

theorem passage (e : Pass a c w u h v) : Passage a c w u h v := by
  have f := receive (Ballot.rankOf _ _ e.height) e.register e.reads
  refine ⟨e,f,?_,?_⟩
  · rw [f.value]
    exact fired a e.register e.reads
  rw [show (kind c w=.halt)=(bit c w=false) by simp [bit]]
  exact f.alarm

theorem activate (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : Ready c w) (r : a.Represents c w u) :
    ∃h v,Passage a c w u h v := by
  obtain ⟨h,v,q⟩ := Coupler.Beacon.command a c ne hw r
  exact ⟨_,_,passage a c q⟩

theorem following (p : Passage a c w u h v) (q : kind c w≠.halt) :
    let z := port u (cell a) h
    Stores z v (rest u (cell a) h) ∧
    (∀i<v.length,valid z i=true ∧
      Fires (a.program c) u (command (a.program c) u (h+1) i) (data z i) ∧
      Stores (run z (143*(i+1))) (v.drop (i+1)) (rest u (cell a) h)) ∧
    valid z v.length=false ∧ ¬detector.eventually (row u (cell a)) := by
  have f := p.active
  rw [bit,decide_eq_true q] at f
  have s := f.returns rfl
  exact ⟨s,fun _ l=>allCommands p.pass.register f l,s.endOf.1,
    fun y=>q (p.alarm.correct.mp y)⟩

theorem veto (p : Passage a c w u h v) (q : kind c w=.halt) :
    let x := contact u (cell a) h
    let z := run (Spark.altered x) 11
    Rotor.Front.Pair.Compass.Queue.Flare.first x 31 ∧
      ¬detector.eventually (Spark.altered x) ∧
      Stores z v (rest u (cell a) h) ∧
      ∀i<v.length,Fires (a.program c) u (command (a.program c) u (h+1) i) (data z i) := by
  have f := p.active.veto (by simp [bit,q])
  have s := f.2.2.1
  refine ⟨f.2.1,?_,s,?_⟩
  · rintro ⟨k,l⟩
    exact f.2.2.2 k ((Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires _).mp l)
  intro i l
  rw [(s.read (List.getElem?_eq_getElem l)).2.1]
  exact phase p.pass.register (List.getElem?_eq_getElem l)

end Rule30.MovingReel.Recast
