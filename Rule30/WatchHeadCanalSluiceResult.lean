import Rule30.WatchHeadCanalSluiceCode
import Rule30.WatchHeadCanalSluiceFlight
import Rule30.WatchHeadCanalSluiceLive
import Rule30.WatchHeadCanalSluiceCost

/-! Unbounded prior writes, a common release deadline, and a single
physical inlet at the generated head. The prefix fixes where and
when the inlet is installed. It does not use the last data bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (detector)

variable (xs : Word) (c : Bool)

theorem works :
    let x := code.row (raw xs c)
    let q := clock xs c
    x=q.x ∧ q.Loaded program ∧ q.E=launch 0 (raw xs c) ∧
    (detector.eventually x ↔ Halts CTS.next goal.marked (CTS.initial program (raw xs c))) ∧
    (detector.eventually x ↔ ∃ i,q.RawReport [4,1,5,0] 3 i 0) ∧
    (∀u,detector.fires (run x u) ↔ u=report xs.length ∧
      q.Mark 4 3 (q.row (age xs))) := by
  rw [encoded]
  have g := result xs c
  refine ⟨rfl,loaded xs c,rfl,g,g.trans
    ((clock xs c).rawObserver (p:=goal) (w:=raw xs c) (loaded xs c) rfl),?_⟩
  intro t
  exact (history xs c t).trans (and_congr_right fun _ => (qualified xs c).symm)

theorem firstMarked :
    let q := clock xs true
    let j := index xs
    let u := age xs
    let t := time xs
    let p := mouth xs
    j=4*(xs.length+weight xs)+15 ∧
    q.RawReport [4,1,5,0] 3 j 0 ∧
    (∀ i<j,¬q.RawReport [4,1,5,0] 3 i 0) ∧
    Age.Run program q 0 j u ∧ q.State (onThree payload) u ∧
    q.P*u=t ∧ q.tap (3*j+1)+↑t=p ∧ run q.x t p=true ∧
    detector.eventually q.x ∧ ¬detector.eventually (Fork.cut q (3*j+1) t) := by
  have g := veto xs
  have h := first xs
  exact ⟨rfl,(reports xs true _).mpr h.1,
    fun i l r => h.2 i l ((reports xs true i).mp r),
    (live xs).2.1,(live xs).2.2,rfl,g.2.1,g.2.2.1,g.2.2.2.2⟩

theorem guarded :
    let x := code.row (raw xs c)
    let t := time xs
    let p := mouth xs
    let d := travel xs
    let s := station xs.length
    t+d=s.ticks ∧ p-↑d=s.point ∧
    (∀ i<p,run x t i=run (idle xs.length) t i) ∧
    (∀ k≤d,run x (t+k) (p-↑k)=c) ∧
    (∀ y : Row,(∀i<p,y i=run x t i) →
      ∀u,detector.fires (run y u) ↔ t+u=report xs.length ∧ y p=true) ∧
    (∀ k≤d,detector.eventually (interrupt xs c k) ↔ c=false) := by
  rw [encoded]
  exact ⟨arrives xs,Int.add_sub_cancel _ _,waiting xs c,fun k h => (journey xs c k h).2,
    fun _ h => only xs c h,reversal xs c⟩

theorem familyAt (m : Nat) :
    (∀x y : Word,x.length=m → y.length=m → (time x=time y ∨ mouth x=mouth y) → x=y) ∧
    (∀j≤m,∃x : Word,x.length=m ∧ index x=4*(m+j)+15 ∧
      detector.eventually (code.row (raw x true)) ∧
      ¬detector.eventually (code.row (raw x false))) := by
  constructor
  · rintro x y a b (h|h)
    · exact firstTime x y (a.trans b.symm) h
    exact firstSite x y (a.trans b.symm) h
  intro j l
  obtain ⟨x,a,b⟩ := weightChoice m j l
  refine ⟨x,a,b,?_⟩
  rw [encoded,encoded,result,result,decision,decision]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
