import Rule30.MovingReelBloomRun

/-!
A fixed test follows a variable-length string of physical substitutions.
Any earlier high returns the marker and suppresses this and every
later test. The inactive half of the data can remain in the suffix.
-/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Ballot (Marked probe)
open HiddenTile.Ivy.Fifo (Word)
open Gauge (base heard)

def Quiet (z : Row) := ∀t,¬lit (run z t)
structure Safe (y : Row) : Prop where
  clear : Clear y
  after : ∀{z},Marked z y → Quiet z

variable {x y z : Row} {w : Word}

theorem safe : Safe base := by
  exact ⟨fun _ _=>rfl,fun h=>Ballot.Marked.quiet (u:=[]) h⟩

theorem Safe.field (a : Safe y) (w : Word) : Safe (Bloom.field w y) := by
  refine ⟨tight w a.clear,?_⟩
  intro z f t
  by_cases l : t<11*(image w).length
  · exact (Ready.advance (.inr f) a.clear).2 _ l
  rw [show t=11*(image w).length+(t-11*(image w).length) by omega,run_add]
  exact a.after (marked f a.clear) _

theorem test (f : Marked z (probe y)) (a : Clear y) :
    Marked (run z 143) y ∧ ∀k≤143,¬lit (run z k) := by
  have q := Ballot.rejected (y:=y) f.2 (by
    intro j l;rw [f.1 j l,probe,if_pos l]) a.weak
  exact ⟨⟨q.1,q.2.1⟩,q.2.2⟩

theorem Safe.check (a : Safe y) : Safe (probe y) := by
  constructor
  · intro j l
    rw [Ballot.edge _ (by omega),Gauge.openField l]
  intro z f t
  have q := test f a.clear
  by_cases l : t≤143
  · exact q.2 t l
  rw [show t=143+(t-143) by omega,run_add]
  exact a.after q.1 _

def trial (w : Word) (y : Row) := field w (probe y)
def ticksOut (w : Word) := 11*(image w).length

theorem answer (w : Word) (a : Safe y) :
    heard (trial w y) (ticksOut w+163) (true∉w) := by
  have f : Ready (trial w y) (field w (probe y)) := .inl rfl
  refine Gauge.heard.shift ?_ (f.advance a.check.clear).2
  constructor
  · intro g
    rw [trial,ticksOut,empty a.check.clear g]
    exact Ballot.wins _
  intro g
  exact a.check.after (written f a.check.clear (Classical.byContradiction g))

theorem live (a : Safe y) (h : true∈w) :
    let x := run (trial w y) (ticksOut w)
    x 9=true ∧ Ballot.Pins x (some false) ∧ Marked (run x 143) y ∧
      Ballot.Marked x (probe y) ∧ Quiet x := by
  have f : Ready (trial w y) (field w (probe y)) := .inl rfl
  have q := written f a.check.clear h
  exact ⟨q.marker,Marked.read (b:=some false) q,(test q a.clear).1,q,a.check.after q⟩

theorem veto (a : Safe y) (h : true∉w) :
    let x := run (trial w y) (ticksOut w+132)
    x 9=false ∧ first x 31 ∧ Marked (run (Spark.altered x) 11) y ∧ Quiet (Spark.altered x) := by
  rw [trial,ticksOut,run_add,empty a.check.clear h]
  have f := Ballot.wins y
  have q := Ballot.rearmed a.clear.weak
  refine ⟨?_,⟨?_,?_⟩,q,?_⟩
  · rw [Ballot.shadow _ (by decide),Gauge.deliver];decide +kernel
  · rw [←run_add];exact f.1
  · intro t l
    rw [←run_add]
    exact f.2 _ (by omega)
  intro t
  by_cases m : t<11
  · change ¬lit (run (Ballot.edit y) t)
    rw [lit,Ballot.upper _ (by omega),Ballot.upper _ (by omega),
      Ballot.upper _ (by omega),Ballot.upper _ (by omega)]
    exact Gauge.silent Ballot.test Gauge.edited _
  rw [show t=11+(t-11) by omega,run_add]
  exact a.after q _

end Rule30.MovingReel.Bloom
