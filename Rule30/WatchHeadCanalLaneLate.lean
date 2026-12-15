import Rule30.WatchHeadCanalLaneEdit

/-! The parent ray remains the highest difference from the
hypothetical zero write. Four ticks before the child, changing
only that ray permanently suppresses the western detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Packet

def near (m : Nat) := T m-4
def late (m n : Nat) := edit m n 7 (near m)

variable (m n : Nat)

theorem finalFour : near m+4=T m := by unfold near;have := enough m;omega

theorem shifted :
    (live m n).tap 7+↑(near m)=station m n+16 ∧
    root m n+↑(near m)=station m n+9 := by
  rw [(pins m n).2.2.1,root]
  have := finalFour m
  omega

private theorem onRay :
    High (run (board m n true) (near m)) (station m n+9) 26942 0x80207 := by
  have h := surface m n
  have p : High (frame (setup m n) (near m)) (root m n) 26942 0x80207 := by
    rw [show near m=span*(533*m*3545+1)+26942 by unfold near T P span;omega,Ruler.add]
    exact (h.repeat sound points.2.2.2.2.2.2.2.2.2 _).check sound (by decide)
      (by unfold seen;decide +kernel)
  have q := p.absolute
  rw [(shifted m n).2] at q
  exact q

theorem lateBit :
    run (board m n true) (near m) (station m n+16)=false ∧ late m n (station m n+16)=true := by
  have q := onRay m n 7
  rw [show station m n+9+↑(7:Nat)=station m n+16 by omega] at q
  rw [late,edit,(shifted m n).1,flip,trial,if_pos rfl,q]
  decide +kernel

private theorem onAltered :
    High (late m n) (station m n+9) 26942 0x80287 := by
  rw [late,edit,(shifted m n).1,show station m n+16=station m n+9+↑(7:Nat) by omega]
  exact (onRay m n).change (j:=7) (by decide)

private theorem retains {x : Row} {a : Int} {z : Nat} (h : High x (a+9) 26942 z) :
    Has x (a+9) 21 z := by
  intro i p
  rw [h,body,if_pos p]

theorem lateTarget :
    Has (run (late m n) 4) (station m n+13) 12 0xa8c := by
  have q := (retains (onAltered m n)).after (m:=12) 4 (by decide)
  rw [show station m n+9+↑(4:Nat)=station m n+13 by omega] at q
  exact q.replace (by decide) (by decide +kernel)

private theorem third (i : Int) (l : i≤station m n+13) :
    run (late m n) 3 i=run (run (board m n true) (near m)) 3 i := by
  by_cases e : i=station m n+13
  · have q := (retains (onAltered m n)).after (m:=2) 3 (by decide) 1 (by decide)
    have p := (retains (onRay m n)).after (m:=2) 3 (by decide) 1 (by decide)
    rw [show i=station m n+9+↑(3:Nat)+↑(1:Nat) by omega,←p,←q]
    decide +kernel
  apply light_cone
  intro j _ hi
  rw [late,edit,(shifted m n).1,flip,trial,if_neg (by omega)]

theorem retained (i : Int) (l : i≤station m n+12) :
    run (late m n) 4 i=run (board m n true) (T m) i := by
  rw [←finalFour,run_add]
  change Rule30.step (run (late m n) 3) i=Rule30.step (run (run (board m n true) (near m)) 3) i
  rw [Rule30.step,Rule30.step,
    third _ _ _ (by omega),third _ _ _ (by omega),third _ _ _ (by omega)]

theorem lateGate : Gate (run (late m n) 4) (station m n) 0xa8c := by
  have q := landing m n true
  refine ⟨?_,?_,lateTarget m n⟩
  · intro i;rw [retained m n _ (by omega),q.1]
  intro i l;rw [retained m n _ (by omega)];exact q.2.1 i l

theorem lateSilence : ¬Watched.alarm.eventually (late m n) := by
  have h := (lateGate m n).1.west.west.west.west.west.west.west.west
  have e : station m n-41-41-41-41-41-41-41-41=Latch.origin 4 (T m-4+n) := by
    have := enough m
    unfold station distance Latch.origin Latch.distance site
    omega
  rw [e] at h
  rintro ⟨t,g⟩
  by_cases b : t≤4
  · exact Latch.before h t b g
  rw [show t=4+(t-4) by omega,run_add] at g
  exact absent (lateGate m n).delayed ⟨_,g⟩

theorem parentRay :
    let c := live m n
    let r := near m-P m*385
    let v := frame (c.row 257) r (c.tap 7)
    Rightmost (frame (c.row 385) r) (frame (c.row 257) r) (c.tap 7) ∧
    trial (run (board m n true) (near m)) (station m n+16) v=late m n := by
  intro c r v
  have h := (passed m n).2.2.2.2 r
  refine ⟨h,?_⟩
  have a : frame (c.row 385) r (c.tap 7)=run (board m n true) (near m) (station m n+16) := by
    change frame (frame (board m n true) (P m*385)) r ((live m n).tap 7)=_
    have p : P m*385+r=near m := by unfold r near T P span;omega
    rw [←Ruler.add,p,frame,(shifted m n).1]
  have d : v≠frame (c.row 385) r (c.tap 7) := Ne.symm h.1
  rw [Bool.eq_not_of_ne d,a,late,edit,(shifted m n).1,flip]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
