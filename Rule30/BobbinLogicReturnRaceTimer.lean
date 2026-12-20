import Rule30.BobbinLogicReturnRaceCodes

/-! Two different countdown formats. Each layer peels in six sweeps.
An early signal on the other countdown removes the entire outstanding
operand and its unselected continuation in the same six sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
open Drift (Sends Wait flat single)
set_option Elab.async false
set_option maxRecDepth 12000

/-- False designates the left timer. True designates the right timer. -/
def aim (b : Bool) : Tape := if b then [3,0,2,4,0,4] else [3,1,4,3,0,4]
def enter (b : Bool) : Tape := if b then [4,3,1,2,4,0] else [4,3,2,4,3,0]
def answer (b : Bool) : Tape := (enter b).tail++[4]

theorem encode {s : Tape} {f : Digit → Tape} {u : Digit → Tape}
    (h : ∀i,Sends s (f i) s (u i)) (w : Tape) :
    Sends s (w.flatMap f) s (w.flatMap u) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h i).join ih

theorem held {f : Digit → Tape}
    (h : ∀i,Wait 5 (f i) [i]) (w : Tape) : Wait 5 (w.flatMap f) w := by
  simpa using encode (s:=flat 5) (f:=f) (u:=fun i => [i]) h w

theorem erased {f : Digit → Tape} {s : Tape}
    (h : ∀i,Sends s (f i) s []) (w : Tape) : Sends s (w.flatMap f) s [] := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih =>
    rw [List.flatMap_cons]
    exact (h i).join ih

def wrap (b : Bool) (w : Tape) :=
  if b then (single w).flatMap right else single (w.flatMap left)

theorem wrapped (b : Bool) (w : Tape) : Wait 6 (wrap b w) w := by
  cases b
  · exact Sends.thenRun (Drift.single_ok _) (held leftHold w)
  exact Sends.thenRun (held rightHold (single w)) (Drift.single_ok _)

theorem cancelLeft (w : Tape) :
    Sends (enter true) (wrap false w) (enter true) [] :=
  Sends.thenRun (Drift.single_ok _) (erased leftErase w)

theorem cancelRight (w : Tape) :
    Sends (aim false) (wrap true w) (aim false) [] :=
  Sends.thenRun (erased rightErase (single w)) (Sends.empty [4])

def timer (b : Bool) (w : Tape) : Nat → Tape
  | 0 => Drift.convert (enter b) (aim b) w
  | n+1 => wrap b (timer b w n)

theorem release (b : Bool) (w : Tape) :
    Sends (enter b) (timer b w 0) (aim b) w :=
  Drift.realizes _ _ _ (by cases b <;> rfl)

theorem peel (b : Bool) (w : Tape) (n : Nat) :
    Wait 6 (timer b w (n+1)) (timer b w n) :=
  wrapped b _

theorem winLeft (u v : Tape) (n : Nat) :
    Sends (enter false) (timer false u 0++timer true v (n+1)) (aim false) u := by
  simpa only [List.append_nil] using (release false u).join (cancelRight (timer true v n))

theorem winRight (u v : Tape) (n : Nat) :
    Sends (enter true) (timer false u (n+1)++timer true v 0) (aim true) v :=
  (cancelLeft _).join (release true _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
