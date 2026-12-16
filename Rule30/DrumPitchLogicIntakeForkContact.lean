import Rule30.DrumPitchLogicIntakeFork

/-! Each candidate data lamp is a writable socket. Setting that
one lamp to v switches the remaining computation to the history
in which the corresponding branch has value v. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def block (m : Mode) (w : Bool) := 6*branch m w+2
def select (w v : Bool) := if v then w else !w
def revised (x : Row) (m : Mode) (w v : Bool) :=
  Return.assign (Penta.Tern.frame (film x) (block m w)) v

private def inner (b : Bool) := mk b true
private def before (b : Bool) : Label := if b then 0 else 1
private def after (b : Bool) : Label := if b then 1 else 2
private def leading (m : Mode) (w : Bool) := (serve m).take (block m w)
private def trailing (m : Mode) (w : Bool) := (serve m).drop (block m w+1)

private theorem ports : ∀b,
    word (before b)=(Socket.spec (outAt (inner b))).input ∧
    front (inner b)=b ∧ inside (inner b)=word (after b) ∧
    inner (!b)=invert (inner b) := by decide +kernel

private theorem cuts : ∀m w a,active m w=true →
    codes (serve m)=codes (leading m w)++(Socket.seq (outAt (inner (a==w)))++codes (trailing m w)) ∧
    (leading m w).length=block m w ∧ (trailing m w).length=53-block m w ∧
    valid (pair m a) (before (a==w)) 0 (leading m w) (entryState (pair m a))=true ∧
    valid (pair m a) (fullState (pair (turn m) a)) (block m w+1)
      (trailing m w) (after (a==w))=true := by decide +kernel

variable {x : Row} {ys : List Nat} {b a w : Bool} {m : Mode}

private theorem contact
    (h : Held x (Socket.seq (outAt (inner b))++ys) 20 (Socket.spec (outAt (inner b))).input)
    (v : Bool) :
    read (film x)=b ∧ Held (Return.assign (film x) v) ys 20 (inside (inner v)) := by
  have high := ((Socket.contacts h).2.trans (Socket.lights (inner b)).1).trans (ports b).2.1
  refine ⟨high,?_⟩
  by_cases e : v=b
  · subst v
    have f : EdgeTrain.put (run (film x) 8) (-1) b=run (film x) 8 := by
      funext i
      rw [EdgeTrain.put]
      split
      · subst i;exact high.symm
      rfl
    rw [Return.assign,f,←run_add,show 8+14=22 by decide]
    change Held (release (film x)) ys 20 (inside (inner b))
    rw [toRelease]
    exact Socket.nextBlock h
  have l : v=(!b) := by cases v <;> cases b <;> first | rfl | contradiction
  have f : EdgeTrain.put (run (film x) 8) (-1) v=Recurrent.toggle (run (film x) 8) (-1) := by
    funext i
    rw [EdgeTrain.put,Recurrent.toggle]
    split
    · subst i;exact l.trans (congrArg Bool.not high.symm)
    rfl
  rw [Return.assign,f,l,(ports b).2.2.2]
  exact Socket.switch (u:=inner b) h

theorem selected : ∀w v,(select w v==w)=v := by decide

theorem insert (h : Held x (codes (serve m)++ys) 20 (word (entryState (pair m a))))
    (on : active m w=true) (v : Bool) :
    Penta.Tern.lamp (film x) (block m w)=(a==w) ∧
      Held (stepBy (revised x m w v) (53-block m w)) ys 20
        (word (fullState (pair (turn m) (select w v)))) := by
  obtain ⟨layout,len,len',ok,_⟩ := cuts m w a on
  rw [layout,List.append_assoc,List.append_assoc] at h
  have p := (runOps h ok).1
  rw [len,(ports _).1] at p
  obtain ⟨lit,t⟩ := contact p v
  have e := (cuts m w (select w v) on).2.2.2.2
  rw [selected] at e
  rw [(ports v).2.2.1] at t
  have r := (runOps t e).1
  rw [place,atLamp] at lit
  rw [len',place] at r
  exact ⟨lit,r⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
