import Rule30.MovingReelHornEdit

/-!
After the test, ten low pulses provide enough clearance to start
another three-stage computation. The suffix and the marker both
survive this passage.
-/
namespace Rule30.MovingReel.Horn
open HiddenTile.Ivy.Fifo (Word)
open Sieve (Tip Ready field image)
open Gauge (base)
open Bloom (Safe Quiet Patch)
open Sand (Difference)
open DoubleRelay.Bobbin.Track (emit)

def pad := List.replicate 10 false
def cover (y : Row) := field y 0 pad

structure Fresh (y : Row) : Prop where
  opened : Open y
  after : ∀{z},Ready z y → Quiet z

variable {z y : Row} {n : Nat} {u w : Word}

theorem fresh : Fresh base := ⟨⟨Sieve.bare,fun _ _=>rfl⟩,Sieve.still⟩

theorem Open.top (a : Open y) {j : Int} (l : -17<j) : y j=base j := by
  by_cases q : j<6
  · rw [a.1 _ l q,Sieve.bare _ l q]
  exact a.2 _ (by omega)

theorem Fresh.field (a : Fresh y) (n : Nat) (w : Word) : Fresh (Sieve.field y n w) := by
  refine ⟨a.opened.field _ _,?_⟩
  intro z g t
  have s := g.advance a.opened.1
  by_cases l : t<11*(image w).length
  · exact s.2 _ l
  rw [show t=11*(image w).length+(t-11*(image w).length) by omega,run_add]
  exact a.after s.1 _

theorem Fresh.input (a : Safe y) (w : Word) : Fresh (Horn.input w y) := by
  have d : Fresh (Ballot.probe y) := ⟨SafeOpen a.check,fun h=>a.check.after h⟩
  exact d.field 0 w

theorem returns (a : Open y) : run (cover y) 110=y :=
  plain (w:=pad) (n:=0) a (by decide)

theorem Fresh.cover (a : Fresh y) : Safe (Horn.cover y) := by
  have g : Fresh (Horn.cover y) := a.field 0 pad
  refine ⟨?_,fun h=>g.after h⟩
  intro j l
  by_cases e : Horn.cover y=base
  · rw [e]
  obtain ⟨k,q⟩ := Difference.rightmost (fun _ h=>g.opened.top h) e
  apply q.2
  apply Int.not_le.mp;intro f
  have d := (q.move 110).1
  rw [returns a.opened,Gauge.phase,a.opened.top (by omega),base,
    Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic] at d
  exact d (Rotor.Front.Pair.Compass.Queue.Flare.same (by omega))

theorem advance (f : Ready z (cover y)) (a : Open y) : Ready (run z 110) y :=
  (Sieve.Ready.advance (n:=0) (v:=pad) f a.1).1

theorem patch (a : Open y) (p : Patch y n) : Patch (cover y) (n+10) :=
  Sieve.fieldPatch a.1 p 0 pad

end Rule30.MovingReel.Horn
