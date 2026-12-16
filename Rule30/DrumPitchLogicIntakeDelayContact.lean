import Rule30.DrumPitchLogicIntakeDelay

/-! The issued lamp is the writable socket for both possible rear
phases. Replacing that exact lamp by v stores v and toggles the
previous rear phase by v. No later command is changed. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def patch (u : Data) (v : Bool) := mk v (rear u)
def sent (u : Data) (v : Bool) := advance true (patch u v)

private def inner (u : Data) := mk (front u) (!rear u)
private def headOps : Ops := 0::(Radix.ops card).take 49
private def tailOps : Ops := [7,15,1]
private def before (u : Data) : Label := [1,3,0,4][u.val]!
private def after (u : Data) : Label := [2,4,1,0][u.val]!

private theorem cuts : ∀u,
    codes launch=codes headOps++(Socket.seq (outAt (inner u))++codes tailOps) ∧
    headOps.length=50 ∧ valid u (before u) 0 headOps (entryState u)=true ∧
    word (before u)=(Socket.spec (outAt (inner u))).input ∧
    front (inner u)=front u ∧ inside (inner u)=word (after u) ∧
    valid u (fullState (advance true u)) 51 tailOps (after u)=true := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data}

private theorem contact
    (h : Held x (Socket.seq (outAt (inner u))++ys) 20 (Socket.spec (outAt (inner u))).input)
    (v : Bool) :
    read (film x)=front u ∧ Held (Return.assign (film x) v) ys 20 (inside (inner (patch u v))) := by
  have high := ((Socket.contacts h).2.trans (Socket.lights (inner u)).1).trans (cuts u).2.2.2.2.1
  refine ⟨high,?_⟩
  by_cases e : v=front u
  · subst v
    have f : EdgeTrain.put (run (film x) 8) (-1) (front u)=run (film x) 8 := by
      funext i
      rw [EdgeTrain.put]
      split
      · subst i;exact high.symm
      rfl
    rw [Return.assign,f,←run_add,show 8+14=22 by decide,
      (by decide : ∀u,patch u (front u)=u) u]
    change Held (release (film x)) ys 20 (inside (inner u))
    rw [toRelease]
    exact Socket.nextBlock h
  have l : v=(!front u) := by revert e;cases v <;> cases front u <;> decide
  have f : EdgeTrain.put (run (film x) 8) (-1) v=Recurrent.toggle (run (film x) 8) (-1) := by
    funext i
    rw [EdgeTrain.put,Recurrent.toggle]
    split
    · subst i;exact l.trans (congrArg Bool.not high.symm)
    rfl
  rw [Return.assign,f,l,(by decide : ∀u,inner (patch u (!front u))=invert (inner u)) u]
  exact Socket.switch (u:=inner u) h

theorem insert (h : Held x (codes launch++ys) 20 (word (entryState u))) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
      Held (stepBy (Return.assign (Penta.Tern.frame (film x) 50) v) 3) ys 20
        (word (fullState (sent u v))) := by
  obtain ⟨layout,len,ok,arrival,_⟩ := cuts u
  rw [layout,List.append_assoc,List.append_assoc] at h
  have p := (runOps h ok).1
  rw [len,arrival] at p
  obtain ⟨lit,t⟩ := contact (u:=u) p v
  have e := (cuts (patch u v)).2.2.2.2.2
  rw [e.1] at t
  have r := (runOps t e.2).1
  rw [place,atLamp] at lit
  rw [place] at r
  exact ⟨lit,r⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
