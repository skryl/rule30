import Rule30.MovingReelHornCausal

/-!
One false-half launch selects its own bank. The test is equivalent
to the absence of any high in the subsequent substitution controls
when the phase path is true, false, true.
-/
namespace Rule30.MovingReel.Horn
open HiddenTile.Ivy.Fifo (Word)
open Sieve (program image odd selected result half Output one)
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Weave (Machine)
open Gauge (heard)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)

def startAt (u : Word) (h : Nat) := run (row u) (11*h)
def time (h : Nat) (v : Word) := 11*h+(span (odd v)+163)

structure Sweep (u : Word) (h : Nat) (v : Word) : Prop where
  active : startAt u h=bank v (rest u h)
  streams : ∀k<(result v).length,(result v)[k]?=some (one (startAt u h) k) ∧
    Output (startAt u h) k k (one (startAt u h) k)
  mark : run (startAt u h) (span (odd v)) 9=true ↔
    Contact (startAt u h) (result v).length
  raw : heard (row u) (time h v) (true∉odd v)
  alarm : heard (row u) (time h v) (¬Contact (startAt u h) (result v).length)
  controls : heard (row u) (time h v) (true∉selected v)

variable {u v P : Word} {h : Nat}

theorem sweep (e : u.length%2^(h+1)=2^h) (p : (machine P).state (false,u) (h+1)=(true,v)) :
    Sweep u h v := by
  have d := arrival e
  rw [←Recast.current e p] at d
  have a : Fresh (rest u h) := secure _ _ _
  have q : startAt u h=bank v (rest u h) := d.1
  have r : heard (row u) (time h v) (¬Contact (startAt u h) (result v).length) := by
    apply Gauge.heard.shift _ d.2
    rw [q,d.1]
    exact receive v a
  refine ⟨q,?_,?_,Gauge.heard.shift ?_ d.2,r,?_⟩
  · rw [q];exact fun _ l=>streams a l
  · rw [q];exact marker _ (guard _ a)
  · rw [d.1];exact signal v a
  rw [q,detected v a] at r
  exact r

theorem physical (e : u.length%2^(h+1)=2^h) :
    ∃v,(machine program).state (false,u) (h+1)=(true,v) ∧ Sweep u h v ∧
    (v.length%4=3 →
      (machine program).state (false,u) (h+1+1)=(false,result v) ∧
      (machine program).state (false,u) (h+1+2)=(true,half v) ∧
      (machine program).state (false,u) (h+1+3)=
        (decide ((half v).length%2=0),image (selected v))) := by
  obtain ⟨v,p,_⟩ := Ballot.sweep program e
  refine ⟨_,p,sweep e p,?_⟩
  intro l
  rw [Machine.advance,p,Machine.advance,p,Machine.advance,p]
  exact Sieve.programSteps l

theorem emptyDark : ¬detector.eventually (row []) := by
  have e : row []=Sieve.push none Gauge.base := by
    rw [row,List.length_nil,Nat.log2_zero];rfl
  rintro ⟨k,g⟩
  rw [e,Rotor.Front.Pair.Compass.Growth.Counter.Stop.fires] at g
  by_cases h : k<11
  · exact dark fresh _ h g
  rw [show k=11+(k-11) by omega,run_add,blank Sieve.bare fresh.opened.2] at g
  exact Gauge.safe _ g

end Rule30.MovingReel.Horn
