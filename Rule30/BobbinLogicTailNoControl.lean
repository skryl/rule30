import Rule30.BobbinLogicTailLock

/-! For the unframed unit 030403 and passive 2, deleting the middle
controller fails for *every* possible clock, including longer and
irregular phase sequences. Cursor 3 also forbids deleting the last
controller, independently of the head digit and of the middle word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse.Lock
open Drift (Sends)
open Action (rep below)
open Ages (unitWord units)
set_option Elab.async false
set_option maxRecDepth 20000

def conflict (x y : Tape) :=
  (Exact.sendFast 0 x).write≠0 ∨ (Exact.sendFast 0 y).write≠0 ∨
    x=y++x.drop y.length ∨ x=x.take (x.length-y.length)++y

instance (x y : Tape) : Decidable (conflict x y) := by unfold conflict;infer_instance

def nextRow (p : Digit) (u : Tape) := (Exact.sendFast p u).ones

def verify : Nat → Tape → Tape → Bool
  | 0,x,y => decide (y≠rep [2] 5) && (decide (conflict x y) || decide (Holds x y))
  | n+1,x,y => decide (y≠rep [2] 5) &&
    (decide (conflict x y) || [0,1,2,3,4].all fun p => verify n (nextRow p x) (nextRow p y))

def Disjoint (s x y : Tape) :=
  ∀a b,s=a++b → ¬EndOf (below y a) (below x a)

variable {s x y u : Tape} {p : Digit}

theorem clear (d : Sends (p::s) x (p::s) u) (m : Sends (p::s) y (p::s) (rep [2] 5))
    (h : Disjoint (p::s) x y) : ¬conflict x y := by
  rw [conflict,Exact.sendFast.eq,Exact.sendFast.eq]
  have z : ¬EndOf y x := h [] (p::s) rfl
  rintro (a|a|a|a)
  · exact a (stable d).1
  · exact a (stable m).1
  · apply z
    rw [a]
    exact EndOf.front _ _
  · apply z
    rw [a]
    exact EndOf.rear _ _

theorem Disjoint.after (h : Disjoint (p::s) x y) :
    Disjoint s (row p x) (row p y) := by
  intro a b e
  exact h (p::a) b (by rw [e];rfl)

theorem verified {n : Nat} (f : verify n x y=true)
    (d : Sends s x s u) (m : Sends s y s (rep [2] 5)) (h : Disjoint s x y) : False := by
  induction n generalizing s x y with
  | zero =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at f
    cases s with
    | nil => exact f.1 m.2
    | cons p s =>
      have z := f.2
      rw [decide_eq_false (clear d m h),Bool.false_or,decide_eq_true_eq] at z
      exact stuck z d m
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at f
    cases s with
    | nil => exact f.1 m.2
    | cons p s =>
      have z := f.2
      rw [decide_eq_false (clear d m h),Bool.false_or,List.all_eq_true] at z
      have g := z p ((show ∀i : Digit,i∈[0,1,2,3,4] by decide) _)
      rw [nextRow,nextRow,Exact.sendFast.eq,Exact.sendFast.eq] at g
      exact ih g (stable d).2 (stable m).2 h.after

set_option maxHeartbeats 4000000 in
theorem checked : verify 5 (units 5) [2]=true := by decide +kernel

theorem impossible (d : Sends s (units 5) s unitWord) (m : Sends s [2] s (rep [2] 5)) :
    False := by
  apply verified checked d m
  intro a b e
  subst s
  have g := ends d m (by decide) 1
  simpa only [rep,List.append_nil] using g

theorem needMiddle {t c : Tape} (d : Sends s (units 5) s unitWord)
    (m : Sends t [2] t (rep [2] 5)) (r : Action.act c s=t) : ¬Ages.Fold.Same c [] := by
  intro z
  rw [←emptyHistory r z] at m
  exact impossible d m

theorem needLast {t b c : Tape} {k : Nat} (w : Sends (3::s) (units k) b [])
    (d : Sends b (units 5) b unitWord) (m : Sends t [2] t (rep [2] 5))
    (r : Action.act c t=s++[3]) : ¬Ages.Fold.Same c [] := by
  intro z
  have h := terminalDisjoint w d m r z (by decide) 1
  exact h (EndOf.rear _ [3,4,1,2,4,0,1,3,4,1,2,3,0,1,3,4,0,2,3,0,1,2,4,0])

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse.Lock
