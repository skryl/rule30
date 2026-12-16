import Rule30.DrumEastLampFilterState

/-! A separate causal comparison for a moving state filter. With a
one-element mask the accepted state has local code 00. Overwriting the
second write port controls the event exactly when the first bit is low. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Recurrent (frame frame_add)
open DrumMirror.Rail (Held)
open Stream.Reader (view)
open EdgeTrain (put)
open Roll (atSame)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

/-- All physical instruction families restore the same two-register
interface, even after replacing the new port value. -/
theorem overwrite {k : Nat} {d f a b : Bool} {x : Row} {ys : List Nat}
    (h : Held x (script k d f++ys) 690 (wide a b)) (v : Bool) :
    Held (frame (put (frame x 579) 517 v) 81) ys 690 (wide b v) := by
  rw [script] at h
  split at h
  · have u := Gate.overwrite h false v
    rw [Lamp.replace,Lamp.physical] at u
    exact u
  rw [List.append_assoc] at h
  have c := (Stream.arrived h).2.2
  rw [suffix] at c
  split at c
  · rw [Stream.after,List.append_assoc] at c
    have u := c.pass (Stream.safeFinish ..) (Stream.delivers ..)
    have t (g : Bool) : (Stream.finish .front g).length=249 := by cases g <;> rfl
    rw [← frame_add,t] at u
    exact Lamp.write u v
  split at c
  · rw [Branch.after,List.append_assoc] at c
    have u := c.pass (protectedFinish _) (valid ..)
    have t (g : Bool) : (finish g).length=249 := by cases g <;> rfl
    rw [← frame_add,t] at u
    exact Lamp.write u v
  rw [Extra.after,List.append_assoc] at c
  have u := c.pass (Extra.protectedFinish ..) (Extra.valid ..)
  rw [← frame_add,Extra.length] at u
  exact Lamp.write u v

theorem front (z : Row) (h : Mealy.stamp z=true) :
    test z=oneOrTwo (z 46) (z 86) (z 76) := by
  have r := (Stream.Reader.seen z .front false).mp h 4 (by decide)
  have u : Branch.observes z=false := by
    cases e : Branch.observes z
    · rfl
    have g := (Branch.observed z).mp e 4 (by decide)
    exact False.elim ((show (Stream.Reader.mark .front false).testBit 4≠
      Branch.marker.testBit 4 by decide) (r.trans g.symm))
  have w : observes z=false := by
    cases e : observes z
    · rfl
    have g := (observed z).mp e 4 (by decide)
    exact False.elim ((show (Stream.Reader.mark .front false).testBit 4≠
      marker.testBit 4 by decide) (r.trans g.symm))
  simp [test,h,u,w]

variable (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem injected (v : Bool) (n : Nat) :
    let p := program ms fs s
    let q := permute (ms j) (runState fs s a b j)
    Held (Short.restart (row p a b tail) j v) (tape p (index j) n) 690 (wide q.1 v) := by
  let p := program ms fs s
  have h := ready p a b tail (11*j+10) n
  rw [issued] at h
  have r := overwrite h v
  have e : frame (origin p a b tail (11*j+10)) 579=view (row p a b tail) (Short.writeTick j) := by
    funext i
    rw [origin,← frame_add,frame,view,row,DrumMirror.Rail.shifted,Stream.Reader.path,Short.writeTick]
    exact atSame (by omega) (by omega)
  have y : (state p a b (11*j+10)).2=(permute (ms j) (runState fs s a b j)).1 := by
    rw [← trajectory,show index j=11*j+10+1 by unfold index;omega,state]
    rfl
  rw [e,y,show 11*j+10+1=index j by unfold index;omega] at r
  exact r

theorem singleton (m : count (ms j) 4=1) (v : Bool) :
    let x := row (program ms fs s) a b tail
    let y := Short.changed x j v
    let z : Row := fun i => run y 5375 (Stream.Reader.path (tick j)+i)
    let q := permute (ms j) (runState fs s a b j)
    test z=(!q.1 && !v) := by
  let p := silenced (plan ms fs s)
  have e : p (index j)=(16,false) := by
    rw [show p=silenced (plan ms fs s) by rfl,entry,header,m]
  have u : Mealy.visible (program ms fs s) (index j+11*0) := by
    change Mealy.visible (Mealy.calibrated p) (index j)
    rw [Mealy.calibratedShow,e]
    exact ⟨by decide,by decide,by unfold index;omega⟩
  have c := Mealy.displayed (p:=p) (j+1) false e
  change xor (program ms fs s (index j)).2 (Stream.sign (prior (program ms fs s) (index j)))=false at c
  have h := Mealy.continueInput (p:=program ms fs s) (j:=index j)
    (a:=(permute (ms j) (runState fs s a b j)).1) (b:=v)
    (injected ms fs s a b tail j v) 0 u
  dsimp only at h ⊢
  rw [Mealy.elapsedInput,show Mealy.tick (j+1+0)=tick j by unfold tick Mealy.tick;omega,
    show index j+11*0=index j by omega,c,state] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨g,k⟩ := Prod.mk.inj h₂
  rw [front _ h₀]
  dsimp only [Nat.mul_zero,Nat.add_zero] at h₁ g k ⊢
  rw [h₁,g,k,oneOrTwo,Bool.false_or]

end Rule30.DrumEast.Lamp.Branch.Filter
