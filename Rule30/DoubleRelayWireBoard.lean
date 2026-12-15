import Rule30.DoubleRelayWireReroute

/-!
A common capacity accepts both counters independently. For each
choice of X and floor(Y/2), changing the opening low bit is a
one-cell edit. It preserves the complete receiver and data bank.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding site
open Recurrent

def room (a y : Nat) := count y+3*a+3
def arrange (m a y : Nat) := bank a (count y) (m-room a y)
def board (m : Nat) (ds : Tape) (q : Bool) (i : Int) :=
  if i<site m m then OutPort.tape ds (target m) (i-site m m)
  else if i=site m m then q else decide (i=site m m+1)
def input (m a y : Nat) : Row := board m (arrange m a y) (low y)

variable {m a y : Nat} {ds : Tape} {q : Bool}

theorem loaded (e : ds.length=m) : At m (board m ds q) ds q := by
  refine ⟨Nat.le_of_eq e,?_,⟨?_,?_⟩,?_⟩
  · rw [e,right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    constructor
    · rw [board,if_neg (by omega),if_neg (by omega),decide_eq_true rfl]
    intro j hj
    rw [board,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]
  · intro j hj
    rw [view,localRow,e,board,if_pos (by omega),Int.add_sub_cancel]
  · rw [view,localRow,e,board,if_neg (by omega),if_neg (by omega),decide_eq_true (by omega)]
  rw [view,localRow,e,board,Int.zero_add,if_neg (by omega),if_pos rfl]

theorem size (h : room a y≤m) : (arrange m a y).length=m := by
  rw [arrange,bankLength];unfold room at h ⊢;omega

theorem supply (h : room a y≤m) :
    At m (input m a y) (bank a (count y) (m-room a y)) (low y) := loaded (size h)

theorem ready (h : room a y≤m) :
    Armed (input m a y) (Rule30.Rotor.Front.Pair.Compass.Queue.Flare.site 0) := by
  have r := (supply h).openKey.1
  change Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key.Open
    (run _ (13*(arrange m a y).length)) _ true at r
  rw [size h] at r
  exact Window.armed r

theorem edge (h : room a y≤m) : East (input m a y) (site m m+1) := by
  have r := (supply h).east
  change East _ (right m (arrange m a y).length) at r
  rwa [size h,right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r

theorem signal (h : room a y≤m) :
    Window.Report (input m a y) (decide ((a+y)%2=0)) (Window.date (horizon m)) := by
  have r := (supply h).report
  rw [runBank,result] at r
  change Window.Report _ _ (time m (arrange m a y).length) at r
  rw [size h] at r
  exact r

theorem transfer (h : room a y≤m) :
    let x := input m a y
    let t := Window.date (horizon m)
    (Halts (step table) (stopped table) (begin a y) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ (a+y)%2=0) ∧
    ((a+y)%2=0 → Column.initialPair x t ∧ Window.alarm.fires (run x t) ∧
      ∀ i<t, ¬Window.alarm.fires (run x i)) := by
  have d := signal h
  exact ⟨(verdict (supply h)).1,d.ever.trans d.hears.symm,d.hears.trans decide_eq_true_iff,
    fun e => ⟨(d.sound (decide_eq_true e)).1,(d.sound (decide_eq_true e)).2,d.quiet⟩⟩

theorem paired (m a k : Nat) :
    input m a (2*k+1)=toggle (input m a (2*k)) (site m m) := by
  have e : count (2*k+1)=count (2*k) := by unfold count;omega
  have b : low (2*k+1)=true := decide_eq_true (by omega)
  have c : low (2*k)=false := decide_eq_false (by omega)
  funext j
  simp only [input,arrange,room,e,b,c,toggle,board]
  by_cases l : j=site m m
  · subst j;simp
  simp [l]

end Rule30.Two.Feedback.Five.Watch.Wire
