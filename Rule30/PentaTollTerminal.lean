import Rule30.PentaTollFork

/-! Even a change made arbitrarily late on a live trajectory
requires no reserve copies of the source program. -/
namespace Rule30.Penta.Toll.Fork
open Rule30.Penta.Splice.Chime (Source)
open Rule30.Penta.Splice.Signal (mode)
open Rule30.Penta.Splice.Signal.Fork (post previous)
open Rule30.HiddenTile.Holly.Home (period)
open Source (board)
open CTS (halted)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k t : Nat}

theorem eventually (h : u.Clear d i) (c : Bool) :
    (∃t,sparse (movie u d i c) t) ↔ Halts CTS.next halted (post u i c) := by
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨j,_,e⟩ := (reports h c t).1.mp ((reports h c t).2.2.mp g)
    exact ⟨2*j,e⟩
  rintro ⟨n,g⟩
  have q : halted (Continue.resume u i c (2*((n+1)/2))) := by
    by_cases e : n%2=0
    · rw [show 2*((n+1)/2)=n by omega];exact g
    rw [show 2*((n+1)/2)=n+1 by omega,Continue.next]
    exact Continue.finished g
  exact ⟨_,(reports h c _).2.2.mpr ((reports h c _).1.mpr ⟨_,rfl,q⟩)⟩

theorem now (h : u.Clear d i) (c : Bool) :
    plate.fires (movie u d i c (anchor i)) ↔ u.test (mode u i,c)=true := by
  rw [(reports h c (anchor i)).1]
  have q : halted (Continue.resume u i c (2*0)) ↔ u.test (mode u i,c)=true := by
    change halted (post u i c) ↔ _
    rw [post]
    split
    · exact ⟨fun _ => by assumption,fun _ => rfl⟩
    exact ⟨by intro a;contradiction,by intro a;contradiction⟩
  constructor
  · rintro ⟨j,e,g⟩
    rw [show j=0 by unfold anchor period at e;omega] at g
    exact q.mp g
  exact fun e => ⟨0,rfl,q.mpr e⟩

theorem tested (h : u.Clear d i) :
    let x := (Source.encoding u).row [d]
    let v := run x (cutAt i) (-64)
    let m := film x i (!v)
    post u i v=u.atStep d (2*(i+1)) ∧
    (plate.fires (run x (anchor i)) ↔ u.test (mode u i,v)=true) ∧
    (plate.fires (m (anchor i)) ↔ u.test (mode u i,!v)=true) ∧
    ((∃t,sparse (run x) t) ↔ Halts CTS.next halted (u.start d)) ∧
    ((∃t,sparse m t) ↔ Halts CTS.next halted (post u i (!v))) ∧
    (∀t,plate.fires (m t) ↔
      ∃j,t=anchor (i+j) ∧ halted (Continue.resume u i (!v) (2*j))) := by
  rw [Source.built]
  refine ⟨?_,Source.offer h,now h _,?_,eventually h _,fun t => (reports h _ t).1⟩
  · dsimp only [cutAt]
    rw [(Source.read h).2.2.2.1]
    exact previous h
  rw [Source.detects]
  have q := (Source.start u d).screen (Source.runs u d)
  exact exists_congr (fun t => (q.taps t).trans (q.vertical t).symm)

end Rule30.Penta.Toll.Fork
