import Rule30.CompassQueueFlareDockOverlap

/-! The original Focus layout also forgets every bit after the
chosen original head at a fixed input length. This applies to
any fixed clock, including one with a nonblank right exterior. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock.Loss
open Pulse (Word)
open Fast (Clock)
open CTS (Program next)
open Focus (test facing age duration address)
open Late (program target)

variable (q : Clock) (p : Program) (u : Word) (b : Bool)

theorem above (w : Word) (i : Int)
    (h : Focus.edge q (duration p u (b::w).length) (address u)≤i) :
    test q p u (b::w) i=q.x (i+Focus.shift q (duration p u (b::w).length) (address u)) := by
  let e := launch 0 (u++b::w)
  let n := duration p u (b::w).length
  have r := (Focus.order q n (address u)).2
  change Focus.edge q n (address u)≤i at h
  change Focus.board (age q e) n (address u) i=q.x (i+Focus.shift q n (address u))
  rw [Focus.before _ _ _ _ (by change Focus.pos q n≤i;omega),
    show Focus.shift (age q e) n (address u)=Focus.shift q n (address u) by
      rw [Focus.shift,Focus.location];rfl]
  exact q.fixed _ _ (by unfold Focus.edge at h;omega)

theorem arrived (w : Word) :
    let n := duration p u (w.length+1)
    run (test q p u (b::w)) (q.P*n)=packet q (address u) (Focus.station (q.P*n)) b := by
  have r := entire q (address u) _ _ 0 _ (Focus.stamp p u (b::w))
  rw [show flag (b::w++Focus.batch p 0 u)=b by cases b <;> rfl,
    show ∀ x,extra x 0=x by intro x;funext i;simp [extra,east,offset],Nat.add_zero] at r
  exact r

theorem identical (w v : Word) (d : w.length=v.length) :
    test q p u (b::w)=test q p u (b::v) := by
  have h := arrived q p u b w
  dsimp only at h
  rw [d,←arrived q p u b v] at h
  apply Classical.byContradiction
  intro e
  refine run_ne_of_bounded e (r:=Focus.edge q (duration p u (v.length+1)) (address u)) ?_ _ h
  intro i l
  rw [above q p u b w i (by rw [List.length_cons,d];omega),
    above q p u b v i (by rw [List.length_cons];omega),List.length_cons,List.length_cons,d]

def input (c : Bool) := [false,false,c]
def start (c : Bool) := test (Focus.Path.seed program) program [false] [false,c]

theorem same : start false=start true :=
  identical _ _ _ _ _ _ rfl

theorem verdict (c : Bool) :
    Halts next target.marked (CTS.initial program (input c)) ↔ c=true := by
  rw [Late.language]
  cases c <;> decide

theorem impossible (d : Row → Prop) :
    ¬∀ c, Halts next target.marked (CTS.initial program (input c)) ↔ d (start c) := by
  intro h
  have g := (h true).mp ((verdict true).mpr rfl)
  rw [←same] at g
  exact Bool.false_ne_true ((verdict false).mp ((h false).mpr g))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock.Loss
