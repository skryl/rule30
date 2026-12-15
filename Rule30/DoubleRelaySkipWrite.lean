import Rule30.DoubleRelaySkipDecision

/-!
At the end of each full level locate the new mode in the
actual signed arithmetic output. Two ticks later this bit reaches
the next head. Its reversal selects the alternate value there,
while the remaining input and date of the alarm stay fixed.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site flow)
open Fixed (Bits)

def trunk (b c : Bool) (bs : Bits) := front b c bs++bank (.pair b) bs 1
def lastTick (b c : Bool) (bs : Bits) := 143*(trunk b c bs).length
def target (m : Nat) (ys : Bits) := address m ys+2
def reversed (m : Nat) (b c : Bool) (bs : Bits) (x : Row) :=
  Recurrent.toggle (run x (lastTick b c bs+141)) (target m (c::bs))

variable {m t : Nat} {x : Row} {q b c r : Bool} {bs : Bits} {vs : Tape}

theorem splitLevel (b c : Bool) (bs : Bits) :
    level b c bs=trunk b c bs++[Task.close b c] := by
  rw [level,trunk,back,List.append_assoc]

theorem lastTime (b c : Bool) (bs : Bits) : lastTick b c bs+143=duration bs := by
  have a := interval b c bs
  rw [splitLevel,List.length_append,List.length_singleton] at a
  unfold lastTick duration
  omega

theorem lastSite (m : Nat) (b c : Bool) (bs : Bits) :
    site m ((Task.close b c).record++tape (route (c::bs))).length-97=target m (c::bs) := by
  rw [target,address,←drift m (.close b c) (tape (route (c::bs)))]
  omega

theorem closing (h : At m x (tape (route (b::c::bs))) q) :
    At m (run x (lastTick b c bs)) ((Task.close b c).record++tape (route (c::bs)))
      (send (trunk b c bs) q) := by
  rw [unfoldRoute,splitLevel,List.append_assoc,List.singleton_append,tape,List.flatMap_append,
    List.flatMap_cons] at h
  exact walk h

theorem closingBit (e : Frame.Peak (c::bs)) (b q : Bool) :
    (Task.close b c).act (send (trunk b c bs) q)=flag b q := by
  have a := (pass b q e).update
  rw [splitLevel,(combined _ _ _).1,send,send] at a
  exact a

theorem write (e : Frame.Peak (c::bs)) (h : At m x (tape (route (b::c::bs))) q) :
    let t := lastTick b c bs+141
    let j := target m (c::bs)
    let y := reversed m b c bs x
    run x t j=flag b q ∧ y j=(!flag b q) ∧
    run x (t+2) (j-2)=flag b q ∧ run y 2 (j-2)=(!flag b q) ∧
    Fork m (c::bs) (run x (duration bs)) (run y 2) (flag b q) := by
  have z := fired (closing h)
  dsimp only [edit] at z
  rw [closingBit e,lastSite,←run_add,←run_add,lastTime] at z
  have a := z.2.2.1
  have d := z.2.2.2.1
  dsimp only [target]
  rw [show lastTick b c bs+141+2=duration bs by have := lastTime b c bs;omega,
    Int.add_sub_cancel]
  exact ⟨z.1,z.2.1,a.bit,d.bit,fork e a d⟩

theorem writeHistory (e : Frame.Peak (c::bs)) (a : At m x vs r)
    (v : At m (run x t) (tape (route (b::c::bs))) q) :
    Window.History x (t+lastTick b c bs+141) (target m (c::bs))
      (outcome (c::bs) (!flag b q)) (Wire.time m vs.length) := by
  have g := closing v
  rw [←run_add] at g
  have h := history a g
  rw [closingBit e,lastSite,(strand _ _).2,(follow e _).update] at h
  exact h

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
