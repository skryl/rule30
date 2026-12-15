import Rule30.CompassGrowthCounterCompareLoop

/-!
Read the natural zero test after a drain or transfer. At the
direct calibration, an intervention at the fixed origin also
selects the next control step and all subsequent observations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
open Fast.Timer (detector fires)
open Clock (align)
open Guard (stamp center)

variable {k : Nat} {p : Program k} {a : Bool} {q r z : Label k}
  {i n x y w : Nat}

def choice (a : Bool) (r z : Label k) (x w : Nat) (b : Bool) :=
  if b then point a z x w else point a r (x-1) w

namespace Result

theorem reading (u : Result p a q r z i n x y w) :
    let c := point a q (n+x) y
    let t := date p q (n+x+y) i n q (x+w)
    let d := direct p c i n q (x+w)
    let e := seed p c i n
    let s := time p c i n
    let v := output p c i
    t=stamp p c i ∧ t<s ∧ s<stamp p c (i+1) ∧
      (detector.fires (run d t) ↔ x=0) ∧ (detector.fires (run e s) ↔ x=0) ∧
      run d t 0=bit v ∧ run e s 0=bit v ∧
      relay v=⟨k,p,choice a r z x w (run d t 0)⟩ ∧
      choice a r z x w (run d t 0)=Two.step p (point a q x w) := by
  let c := point a q (n+x) y
  have f := u.command
  have g := u.decision
  have l := u.timing
  have h : active p c i=x := by rw [active,u.at_test,tested u.instruction]
  have e := u.at_test
  dsimp only at f g ⊢
  rw [label,sum] at l f
  rw [show active p (point a q (n+x) y) i=x from h,e,branch_at u.instruction] at f
  rw [show active p (point a q (n+x) y) i=x from h] at g
  exact ⟨l,by rw [l];exact g.1,g.2.1,f.2.1,g.2.2.2.2.1,f.1,g.2.2.1,f.2.2⟩

theorem reach (u : Result p a q r z i n x y w) (b : Bool) (j : Nat) :
    let c := point a q (n+x) y
    let t := date p q (n+x+y) i n q (x+w)
    let d := direct p c i n q (x+w)
    let s := samples p c i n q (x+w) b
    let v := write (output p c i) b
    let h := t+Clock.date (jump v) (move v) j
    let state := source p (choice a r z x w b) j
    Clock.Edited s d t 0 b ∧ (s t).data 0=b ∧
      relay v=⟨k,p,choice a r z x w b⟩ ∧
      Clock.Walker.track (center s) h=.back 0 ∧
      report (align (center s h))=⟨k,p,state⟩ ∧
      bit (align (center s h))=expected p state := by
  have f := u.selected b j
  dsimp only at f
  rw [label,sum,u.at_test,branch_at u.instruction] at f
  exact f

theorem resume (u : Result p a q r z i n x y w) (g : p r=credit a q) :
    let c := point a q (n+x) y
    let t := date p q (n+x+y) i n q (x+w)
    let s := samples p c i n q (x+w) false
    let v := write (output p c i) false
    let h := t+Clock.date (jump v) (move v) 1
    report (align (center s h))=⟨k,p,point a q (x-1) (w+1)⟩ := by
  have f := (u.reach false 1).2.2.2.2.1
  have e : source p (choice a r z x w false) 1=point a q (x-1) (w+1) := increment g _ _
  rw [e] at f
  exact f

end Result

namespace Pad

open Delay.Pad (even)

theorem dec_at (e : p q=dec a r z) :
    Delay.Pad.program p (Delay.Pad.label q)=dec a (Delay.Pad.label r) (Delay.Pad.label z) := by
  have h := Delay.Pad.fetched p ⟨q,0,0⟩
  change Delay.Pad.program p (Delay.Pad.label q)=Delay.Pad.convert (p q) at h
  rw [h,e]
  cases a <;> rfl

theorem credit_at (e : p r=credit a q) :
    Delay.Pad.program p (Delay.Pad.label r)=credit a (Delay.Pad.label q) := by
  have h := Delay.Pad.fetched p ⟨r,0,0⟩
  change Delay.Pad.program p (Delay.Pad.label r)=Delay.Pad.convert (p r) at h
  rw [h,e]
  cases a <;> rfl

theorem drain (e : p q=dec a q z) (g : 0<n) :
    Result (Delay.Pad.program p) a (Delay.Pad.label q) (Delay.Pad.label q)
      (Delay.Pad.label z) n n x y y :=
  Compare.drain (dec_at e) g (Or.inl (even _))

theorem transfer (e : p q=dec a r z) (f : p r=credit a q) (g : 0<n) :
    Result (Delay.Pad.program p) a (Delay.Pad.label q) (Delay.Pad.label r)
      (Delay.Pad.label z) (2*n) n x y (y+n) :=
  Compare.transfer (dec_at e) (credit_at f) g (Or.inl (even _))

end Pad

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Compare
