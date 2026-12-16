import Rule30.TagRelaySixteenSwitch
import Rule30.TagRelaySixteenSwitchWideChart

/-! Concatenate any list of raw moving instructions. Elapsed time and
westward displacement depend only on that list, never on the input. -/
namespace Rule30.TagRelay.Sixteen.Switch
open HiddenTile
set_option maxRecDepth 6000
open HiddenTile.Holly.Home.Four (Nibble Store shiftBy carry)
open Fir (view)

namespace Wide

def supply (long : Bool) := install (ticks long) (width long) (face long) (edges long)

theorem step {x y : Row} {long : Bool} {i : Nibble} (h : Store x (supply long y) i) :
    Store (view (run x (ticks long)) (↑(ticks long)-↑(width long))) y (move long i) := by
  obtain ⟨u,_,v⟩ := verified long i
  exact transmit h u v

end Wide

inductive Op where
  | spin (k : Nat)
  | key (merge : Bool)
  | wide (long : Bool)

namespace Op

def ticks : Op → Nat
  | spin k => 13*k
  | key _ => 409
  | wide b => Wide.ticks b

def distance : Op → Nat
  | spin k => 6*k
  | key _ => 168
  | wide b => if b then 206 else 177

def act : Op → Nibble → Nibble
  | spin k => fun i => shiftBy i k
  | key b => move b
  | wide b => Wide.move b

def issue : Op → Row → Row
  | spin k => carry k
  | key b => supply b
  | wide b => Wide.supply b

theorem play (u : Op) {x y : Row} {i : Nibble} (h : Store x (u.issue y) i) :
    Store (view (run x u.ticks) (-↑u.distance)) y (u.act i) := by
  cases u with
  | spin k =>
    have g := HiddenTile.Holly.Home.Four.loop h
    have e : Recurrent.frame x k=view (run x (13*k)) (-↑(6*k : Nat)) := by
      funext j
      rw [Recurrent.frame,view]
      congr 1;omega
    rwa [e] at g
  | key b => exact step h
  | wide b =>
    cases b
    · exact Wide.step (long:=false) h
    · exact Wide.step (long:=true) h

end Op

abbrev Program := List Op

def ticks : Program → Nat
  | [] => 0
  | u::p => u.ticks+ticks p

def distance : Program → Nat
  | [] => 0
  | u::p => u.distance+distance p

def eval : Program → Nibble → Nibble
  | [],i => i
  | u::p,i => eval p (u.act i)

def issue : Program → Row → Row
  | [],y => y
  | u::p,y => u.issue (issue p y)

@[simp] theorem ticks_append (p q : Program) : ticks (p++q)=ticks p+ticks q := by
  induction p with
  | nil => simp [ticks]
  | cons _ _ ih => simp [ticks,ih,Nat.add_assoc]

@[simp] theorem distance_append (p q : Program) : distance (p++q)=distance p+distance q := by
  induction p with
  | nil => simp [distance]
  | cons _ _ ih => simp [distance,ih,Nat.add_assoc]

theorem eval_append (p q : Program) (i : Nibble) : eval (p++q) i=eval q (eval p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [eval,ih]

theorem issue_append (p q : Program) (y : Row) : issue (p++q) y=issue p (issue q y) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [issue,ih]

theorem execute (p : Program) {x y : Row} {i : Nibble} (h : Store x (issue p y) i) :
    Store (view (run x (ticks p)) (-↑(distance p))) y (eval p i) := by
  induction p generalizing x i with
  | nil =>
    have e : view (run x (ticks [])) (-↑(distance []))=x := by
      funext j
      simp [ticks,distance,view,run]
    rw [e]
    exact h
  | cons u p ih =>
    have g := ih (u.play h)
    have e : view (run (view (run x u.ticks) (-↑u.distance)) (ticks p)) (-↑(distance p))=
        view (run x (ticks (u::p))) (-↑(distance (u::p))) := by
      funext j
      rw [Fir.view_run,←run_add,view,view,view,ticks,distance]
      congr 1;omega
    rw [e] at g
    exact g

end Rule30.TagRelay.Sixteen.Switch
