import Rule30.BobbinLogicReturnReusableFrame

/-! Connect an ordinary read, write or clear to a test in either
orientation. The test itself has an unbounded exact cycle on zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Stack (Banks)
open Sample (Frame)
open Drift (Sends convert)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def start (a : Code) : Banks :=
  ⟨convert (route .ordinary) (route a.x) a.ctrl.front,
   convert (route a.x) (route a.y) a.ctrl.center,
   convert (route a.y) (route .ordinary) a.ctrl.back⟩

theorem changeFormat (a : Code) (x y : Nat) :
    turns ((ordinary (start a)).load x y) 15=a.load x y := by
  let c := route Kind.ordinary
  have h := Drift.realizes c (route a.x) a.ctrl.front ((length _).trans (length _).symm)
  have m := Drift.realizes (route a.x) (route a.y) a.ctrl.center ((length _).trans (length _).symm)
  have b := Drift.realizes (route a.y) c a.ctrl.back ((length _).trans (length _).symm)
  have g : Sends c ((ordinary (start a)).load x y).ones c (a.load x y).ones :=
    (((h.join (Scale.copies (write _) (Stack.count x))).join m).join
    (Scale.copies (write _) (Stack.count y))).join b
  have k := Scale.closes (p:=0) (q:=0) (i:=c)
    (a:=((ordinary (start a)).load x y).ones) (by rw [g.1];rfl)
  rw [g.2] at k
  exact k

theorem left_zero (a : Code) (y k : Nat) :
    turns ((left a).load 0 y) (2*k)=(left a).load 0 y :=
  Latch.again (left_idle a y) k

theorem right_zero (a : Code) (x k : Nat) :
    turns ((right a).load x 0) (2*k)=(right a).load x 0 :=
  Latch.again (right_idle a x) k

theorem left_literal (a : Code) (y k : Nat) :
    let w := Latch.literal (left a).frame 0 y
    line source w (stamp w (2*k))=w ∧ phase (stamp w (2*k))=0 :=
  (left_idle a y).returns k

theorem right_literal (a : Code) (x k : Nat) :
    let w := Latch.literal (right a).frame x 0
    line source w (stamp w (2*k))=w ∧ phase (stamp w (2*k))=0 :=
  (right_idle a x).returns k

theorem left_halts (a : Code) (x y : Nat) :
    drains ((left a).load x y) ↔ x≠0 ∧ drains (a.load (x-1) y) := by
  cases x with
  | zero =>
    have g : ¬drains ((left a).load 0 y) :=
      Latch.forever (left_idle a y) (Frame.present_at (left_present a) 0 y)
    simp [g]
  | succ x =>
    rw [Depth.drop _ 58,left_positive]
    simp

theorem right_halts (a : Code) (x y : Nat) :
    drains ((right a).load x y) ↔ y≠0 ∧ drains (a.load x (y-1)) := by
  cases y with
  | zero =>
    have g : ¬drains ((right a).load x 0) :=
      Latch.forever (right_idle a x) (Frame.present_at (right_present a) x 0)
    simp [g]
  | succ y =>
    rw [Depth.drop _ 58,right_positive]
    simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
