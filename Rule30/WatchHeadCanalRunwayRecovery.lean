import Rule30.WatchHeadCanalRunwayContact
import Rule30.WatchHeadCanalRunwayDoubleMark
import Rule30.WatchHeadCanalRunwayDoubleParent

/-! On two unaltered commands, either change alone blocks every
report. Applying both restores the original bit on the child ray
and restores transmission, at a different time. A damaged clock
need not have a legal marked parse even then. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Clock)
open Compass.Pulse (Word)

def reset (c : Clock) (r t d : Nat) :=
  flip (run (Fork.cut c r t) d) (c.tap 10+↑(t+d:Nat))

def Recovered (c : Clock) (r t d : Nat) (p : Bool) (s : Nat) :=
  let i := c.tap 10+↑(t+d:Nat)
  OffAfter c r t ∧ OffAfter c 10 (t+d) ∧
    run c.x (t+d) i=p ∧ run (Fork.cut c r t) d i=(!p) ∧
    reset c r t d i=p ∧ Watched.Control.First (reset c r t d) (s-(t+d))

variable (n : Nat)

private theorem recover {r t d j k s : Nat} {p : Bool} {w : Word}
    (a : (sender n w).tap r=root n+↑j) (b : (sender n w).tap 10=root n+↑k)
    (f : OffAfter (sender n w) r t) (g : OffAfter (sender n w) 10 (t+d))
    (v : run (sender n w).x (t+d) ((sender n w).tap 10+↑(t+d:Nat))=p)
    (h : run (edit n w t j) d (root n+↑k+↑(t+d:Nat))=(!p))
    (q : Watched.Control.First (twice n w t j d k) (s-(t+d))) :
    Recovered (sender n w) r t d p s := by
  refine ⟨f,g,v,?_,?_,?_⟩
  · rw [link n w r t j a,b,h]
  · rw [reset,link n w r t j a,b,flip,trial,if_pos rfl,h,Bool.not_not]
  rw [reset,link n w r t j a,b]
  exact q

theorem bothMarks :
    Recovered (sender n [true,true]) 4 770 6288 true (4312345+129*n) := by
  have l := generatedMark n true
  refine recover n (j:=24) (k:=5) (pair n true true).2.1 (later n true).2
    (directMark n true).2.2.2.2.2 l.2.2.2.2.2 ?_ ?_ ?_
  · rw [show 770+6288=7058 by decide]
    have h := l.2.2.1
    rw [show 2*finalStep true=7058 by decide] at h
    exact h
  · rw [show 770+6288=7058 by decide]
    exact lostMark n
  rw [show 4312345+129*n-(770+6288)=4305287+129*n by omega]
  exact restoreMark n

theorem parentChild :
    Recovered (sender n [true,false]) 7 818 6272 false (4312345+129*n) := by
  have l := generatedMark n false
  refine recover n (j:=18) (k:=8) (later n false).1 (later n false).2
    (firstMiss n).2.2.2.2.1 l.2.2.2.2.2 ?_ ?_ ?_
  · rw [show 818+6272=7090 by decide]
    have h := l.2.2.1
    rw [show 2*finalStep false=7090 by decide] at h
    exact h
  · rw [show 818+6272=7090 by decide]
    exact lostParent n
  rw [show 4312345+129*n-(818+6272)=4305255+129*n by omega]
  exact restoreParent n

theorem stillDamaged :
    let c := sender n [true,false]
    let x := reset c 7 818 6272
    Watched.alarm.eventually x ∧ ¬c.Mark 2 1 (fun i => x (i+↑(7090:Nat))) := by
  intro c x
  have e : 818+6272=c.P*3545 := by unfold c;rw [rate]
  have h := Fork.contrast (r:=7) e
  have u := c.decreasing (j:=7) (k:=10) (by decide)
  have same (i : Int) (l : c.tap 7≤i) : x (i+↑(7090:Nat))=Fork.viewed c 7 818 6272 i := by
    rw [show x=reset c 7 818 6272 from rfl,reset,flip,trial,if_neg (by omega)]
    rfl
  refine ⟨⟨_,(parentChild n).2.2.2.2.2.1⟩,?_⟩
  apply Lane.lost (n:=3545) (r:=7) (by unfold c;rw [age];decide +kernel) (by decide)
  constructor
  · exact fun g => h.1 ((same (c.tap 7) (by omega)).symm.trans g)
  intro i l
  exact (same i (by omega)).trans (h.2 i l)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
