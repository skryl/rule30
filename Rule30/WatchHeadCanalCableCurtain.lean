import Rule30.WatchHeadCanalCableCode

/-! The full field through the release pin agrees with a single
Cable.idle orbit on every ordinary tick before release. During every
candidate computation this holds for half the extra cable as well. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Cable (anchor)
open ForwardLoom.Scale (detector)

def halfway (N : Nat) := (station N).point+↑((station N).ticks/2)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem pulse : (link xs n b).message.pulse=b := payloadBit xs n b

theorem location :
    (clock xs n b).tap (address xs.length n+1)+↑(time xs n)=mouth xs n :=
  (link xs n b).location

theorem headValue : run (start xs n b) (time xs n) (mouth xs n)=b :=
  (link xs n b).contact.trans (pulse xs n b)

theorem prepared :
    Cable.Fresh (station (size xs.length n))
      (run (start xs n b) (time xs n)) (time xs n) :=
  (link xs n b).waiting

theorem early (t : Nat) (e : 64*t≤(station (size xs.length n)).ticks)
    (i : Int) (h : i≤halfway (size xs.length n)) :
    run (start xs n b) t i=run (Cable.idle (station (size xs.length n))) t i := by
  have z := clearance xs n
  have w : 0<time xs n := (window xs n).1
  have q := Cable.agreement (station (size xs.length n)) (sender xs n b).ready
    (fits xs n) t i
  refine q ?_
  change i≤anchor (station (size xs.length n))+Cable.cut (time xs n) t
  unfold halfway station at h
  unfold station at e
  unfold anchor station Cable.cut
  omega

theorem split (i : Int) :
    let N := size xs.length n
    let s := station N
    start xs n b i=if i≤halfway N then Cable.idle s i else (sender xs n b).packet (i-anchor s) := by
  dsimp only
  split
  · rename_i h
    have g := early xs n b 0 (by omega) i h
    rwa [run,run] at g
  rename_i h
  change Cable.join (station (size xs.length n)) (sender xs n b).packet i=_
  rw [Cable.join,if_neg (by unfold ForwardLoom.Balance.Station.ray;unfold halfway at h;omega)]
  rfl

theorem untouched (t : Nat) (e : t<(station (size xs.length n)).ticks)
    (i : Int) (h : i≤(station (size xs.length n)).point) :
    run (start xs n b) t i=run (Cable.idle (station (size xs.length n))) t i :=
  (link xs n b).unchanged t e i h

theorem cold (N : Nat) : ¬detector.eventually (Cable.idle (station N)) := Cable.silent _

theorem released :
    let s := station (size xs.length n)
    run (start xs n b) s.ticks s.point=b := by
  have a : 4∣(station (size xs.length n)).ticks := by
    rw [station,Sluice.deadline,Sluice.scale]
    exact Nat.pow_dvd_pow 2 (by omega : 2≤_)
  exact (Cable.pin _ (sender xs n b).ready (fits xs n) (alignedTime xs n) a).trans
    (exposed xs n b)

theorem history (u : Nat) :
    detector.fires (run (start xs n b) u) ↔ u=report (size xs.length n) ∧ b=true := by
  have h := (sender xs n b).history (height (size xs.length n)) (fits xs n) u
  rw [payloadBit] at h
  exact h

theorem result : detector.eventually (start xs n b) ↔ b=true := by
  constructor
  · rintro ⟨u,f⟩
    exact ((history xs n b u).mp f).2
  exact fun h => ⟨_,(history xs n b _).mpr ⟨rfl,h⟩⟩

theorem distance (k : Nat) (h : height (size xs.length n)≤k) :
    30*(sender xs n b).duration≤(Sluice.station k).ticks := by
  have a := fits xs n
  rw [station,Sluice.deadline,Sluice.scale] at a
  rw [Sluice.deadline,Sluice.scale]
  exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by omega))

theorem portable (k : Nat) (h : height (size xs.length n)≤k) (u : Nat) :
    detector.fires (run (Cable.join (Sluice.station k) (sender xs n b).packet) u) ↔
      u=Sluice.report k ∧ b=true := by
  have a := (sender xs n b).history k (distance xs n b k h) u
  rw [payloadBit] at a
  exact a

end Rule30.SparseTag.Tide.Fixed
