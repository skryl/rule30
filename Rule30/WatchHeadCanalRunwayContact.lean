import Rule30.WatchHeadCanalRunwayCommands
import Rule30.WatchHeadCanalRunwaySingle
import Rule30.WatchHeadCanalRunwayVeto
import Rule30.WatchHeadCanalRunwaySecond
import Rule30.WatchHeadCanalRunwayEmpty
import Rule30.WatchHeadCanalRunwayMiss
import Rule30.WatchHeadCanalRunwayParent

/-! Marked launches and separate interventions. Physical
polarity is a measured bit, distinct from the logical symbol.
Every direct mark veto excludes every future stationary report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Clock)
open Compass.Pulse (Word)
open Fork (viewed)

def OffAfter (c : Clock) (r t : Nat) := ¬Watched.alarm.eventually (Fork.cut c r t)

def Tested (c : Clock) (j m t : Nat) (p : Bool) : Prop :=
  let r := j+1
  let i := c.tap r+↑t
  c.P*m=t ∧ c.Mark 2 1 (c.row m) ∧
    run c.x t i=p ∧ Fork.cut c r t i=(!p) ∧
    ¬c.Mark 2 1 (viewed c r t 0) ∧ OffAfter c r t

private theorem verify {c : Clock} {j m t : Nat} {w : Word} {p : Bool}
    (q : c.P*m=t) (e : c.E+m=launch j (true::w))
    (h : c.Mark 2 1 (c.row m)) (v : c.row m (c.tap (j+1))=p)
    (l : OffAfter c (j+1) t) : Tested c j m t p := by
  have i : run c.x t (c.tap (j+1)+↑t)=p := by rw [←q];exact v
  refine ⟨q,h,i,(Fork.flipValue c (j+1) _).trans (by rw [i]),
    Fork.noMark e (Fork.contrast (m:=m) (t:=t) (d:=0) (by omega)) _ _,l⟩

variable (n : Nat)

theorem link (w : Word) (r t j : Nat) (h : (sender n w).tap r=root n+↑j) :
    Fork.cut (sender n w) r t=edit n w t j := by rw [Fork.cut,h,actual,edit]

private theorem off {w : Word} {r t j : Nat} (h : (sender n w).tap r=root n+↑j)
    (q : ¬Watched.alarm.eventually (edit n w t j)) : OffAfter (sender n w) r t := by
  rw [OffAfter,link n w r t j h]
  exact q

theorem singletonMark : Tested (sender n [true]) 3 49 98 true :=
  verify (w:=[]) (by rw [rate]) (single n).2.1.2.2.2.2 (single n).2.2.2 (firstLevel n).1
    (off n (singleton n true).2.1 (denyOne n))

theorem directMark (a : Bool) :
    Tested (sender n [a,true]) 3 (Fork.first a) (2*Fork.first a) (!a) := by
  refine verify (w:=Fork.rest a) (by rw [rate]) (firstPass n a true).2.2.2.2.2
    ((firstState n a true).2.1.mpr rfl) ?_ ?_
  · cases a
    · exact (firstLevel n).2
    exact (levels n true).1
  cases a
  · exact off n (pair n false true).2.1 (denyEarly n)
  exact off n (pair n true true).2.1 (denyBoth n)

theorem generatedMark (b : Bool) :
    Tested (sender n [true,b]) 9 (finalStep b) (2*finalStep b) b := by
  refine verify (w:=[]) (by rw [rate]) (further n b).2.2.2.2.2
    (generated n b).2.2.2.1 (levels n b).2.2.2 ?_
  cases b
  · exact off n (later n false).2 (denyChild n)
  exact off n (later n true).2 (secondVeto n)

theorem firstMiss :
    let c := sender n [true,false]
    ¬c.Mark 2 1 (c.row 385) ∧ OffAfter c 1 0 ∧
    OffAfter c 4 770 ∧ OffAfter c 7 770 ∧ OffAfter c 7 818 ∧
    Tested c 9 3545 7090 false :=
  ⟨fun h => Bool.false_ne_true ((firstState n true false).2.1.mp h),
    off n (pair n true false).1 (denyHead n),off n (pair n true false).2.1 (denyMiss n),
    off n (later n false).1 (denyBirth n),off n (later n false).1 (denyParent n),
    generatedMark n false⟩

theorem headToggle : Fork.cut (sender n [true]) 1 0=place n [false] := by
  rw [Fork.cut,(singleton n true).1,actual,Int.natCast_zero,Int.add_zero,run]
  have p := Fork.switch (upper n [true]) 32
  rw [show bits [true] ^^^ 2^32=bits [false] by decide +kernel] at p
  funext i
  by_cases h : i<root n
  · rw [flip,trial,if_neg (by omega),place,place,western n _ _ i h,western n _ _ i h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=root n+↑j := ⟨(i-root n).toNat,by omega⟩
  exact (p j).trans (upper n [false] j).symm

theorem headSilent : OffAfter (sender n [true]) 1 0 := by
  rw [OffAfter,headToggle]
  exact zero n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
