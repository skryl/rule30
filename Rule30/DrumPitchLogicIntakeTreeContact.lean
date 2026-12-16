import Rule30.DrumPitchLogicIntakeTree

/-! All three data lamps can write the shared bit. A change at
an earlier lamp can affect later lamps in the same slot. The
two-bit exit packet and every unread command remain available. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def revised (x : Row) (t : Fin 3) (v : Bool) :=
  Return.assign (Penta.Tern.frame (film x) (block t)) v

private def inner (u : Data) := mk (front u) (!rear u)
private def before (u : Data) : Label := [1,3,0,4][u.val]!
private def after (u : Data) : Label := [2,4,1,0][u.val]!
private def leading (t : Fin 3) := launch.take (block t)
private def trailing (t : Fin 3) := launch.drop (block t+1)

private theorem ports : ∀u,
    word (before u)=(Socket.spec (outAt (inner u))).input ∧
    front (inner u)=front u ∧ inside (inner u)=word (after u) := by decide +kernel

private theorem cuts : ∀t u,
    codes launch=codes (leading t)++(Socket.seq (outAt (inner u))++codes (trailing t)) ∧
    (leading t).length=block t ∧ (trailing t).length=53-block t ∧
    valid u (before u) 0 (leading t) (entryState u)=true ∧
    valid u (fullState (Delay.advance true u)) (block t+1) (trailing t) (after u)=true := by
  decide +kernel

variable {x : Row} {ys : List Nat} {u : Data}

private theorem contact
    (h : Held x (Socket.seq (outAt (inner u))++ys) 20 (Socket.spec (outAt (inner u))).input)
    (v : Bool) :
    read (film x)=front u ∧ Held (Return.assign (film x) v) ys 20 (inside (inner (Delay.patch u v))) := by
  have high := ((Socket.contacts h).2.trans (Socket.lights (inner u)).1).trans (ports u).2.1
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
      (by decide : ∀u,Delay.patch u (front u)=u) u]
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
  rw [Return.assign,f,l,(by decide : ∀u,inner (Delay.patch u (!front u))=invert (inner u)) u]
  exact Socket.switch (u:=inner u) h

theorem insert (h : Held x (codes launch++ys) 20 (word (entryState u))) (t : Fin 3) (v : Bool) :
    Penta.Tern.lamp (film x) (block t)=front u ∧
      Held (stepBy (revised x t v) (53-block t)) ys 20 (word (fullState (Delay.sent u v))) := by
  obtain ⟨layout,len,len',ok,_⟩ := cuts t u
  rw [layout,List.append_assoc,List.append_assoc] at h
  have p := (runOps h ok).1
  rw [len,(ports _).1] at p
  obtain ⟨lit,d⟩ := contact p v
  rw [(ports _).2.2] at d
  have r := (runOps d (cuts t (Delay.patch u v)).2.2.2.2).1
  rw [place,atLamp] at lit
  rw [len',place] at r
  exact ⟨lit,r⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
