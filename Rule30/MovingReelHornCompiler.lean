import Rule30.MovingReelHornTrack

/-!
For the compiled machine, the third-stream contact detects whether
the activation is live. The nine-bit expansion is still specific to
the literal program. Arbitrary payloads have the same zero test.
The existential statement requires a supplied source register.
-/
namespace Rule30.MovingReel.Horn
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine Alphabet Controller kind)
open Sieve (result)

def Receives (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(false,v) ∧ detector.eventually (row v)

theorem equivalent (u : Word) : detector.eventually (row u) ↔ detector.eventually (Bloom.row u) := by
  by_cases p : 0<u.length
  · obtain ⟨h,e⟩ := Ballot.existsRank p
    obtain ⟨v,g,_⟩ := Ballot.sweep Sieve.program e
    exact (sweep e g).raw.correct.trans (Bloom.sweep e g).alarm.correct.symm
  rw [show u=[] from List.eq_nil_of_length_eq_zero (by omega)]
  exact iff_of_false emptyDark Bloom.emptyDark

theorem receives (P u : Word) : Receives P u ↔ Bloom.Receives P u := by
  unfold Receives Bloom.Receives
  simp only [equivalent]

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u : Word}

theorem activate (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (hw : DoubleRelay.Bobbin.Track.Ready c w) (r : a.Represents c w u) :
    ∃h v,Coupler.Beacon.Pass a c w u h v ∧ Sweep u h v ∧
      (Contact (startAt u h) (result v).length ↔ kind c w≠.halt) ∧
      Gauge.heard (row u) (time h v) (kind c w=.halt) := by
  obtain ⟨h,v,b⟩ := Gauge.activate a c ne hw r
  have s := sweep (Ballot.rankOf _ _ b.pass.height) b.pass.register
  have m : (kind c w=.halt)=(true∉Sieve.odd v) := propext
    (b.alarm.correct.symm.trans (Gauge.report (Sieve.odd v)).correct)
  have q : Gauge.heard (row u) (time h v) (kind c w=.halt) := by rw [m];exact s.raw
  refine ⟨_,_,b.pass,s,?_,q⟩
  have d := q.correct.symm.trans s.alarm.correct
  exact ⟨fun f g=>d.mp g f,fun g=>Classical.byContradiction (fun f=>g (d.mpr f))⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    Receives DoubleRelay.Bobbin.Track.Twin.Fixed.P (Coupler.Beacon.raw p s) ↔
    Halts (Two.step p) (Two.stopped p) s :=
  (receives _ _).trans (Bloom.fixed p s)

end Rule30.MovingReel.Horn
