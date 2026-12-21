import Rule30.BobbinLogicReturnCyclerTwinTwist

/-!
Finite certificate for joint restoration of the three control words.
One extra sweep may absorb spelling differences across any of the
cuts. Four samples suffice for all pairs of unbounded register sizes,
including the population whose unit changes the phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Action (act below rep)
open Reel (ticks)
open Five (store)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000

def Matches (left : Bool) (a : Nat) (u v : Control) (x y : Nat) :=
  send 0 (plan left u y (a*x))=send 0 (plan left v y (a*x))

theorem across {left : Bool} {a : Nat} {u v : Control} {y : Nat}
    (h : Matches left a u v 0 y) (g : Matches left a u v 1 y)
    (x : Nat) : Matches left a u v x y := by
  let l (c : Control) := if left then c.front++store y++c.mid else c.front
  let r (c : Control) := if left then c.last else c.mid++store y++c.last
  have j c n : plan left c y (a*n)=l c ++ rep (ticks 2 a) n ++ r c := by
    cases left <;> simp only [plan,layout,l,r,ticks,rep.mul,List.append_assoc,if_true,
      Bool.false_eq_true,if_false]
  simp only [Matches,j] at h g ⊢
  exact Twist.all h g x

theorem along {left : Bool} {a : Nat} {u v : Control} {x : Nat}
    (h : Matches left a u v x 0) (g : Matches left a u v x 1)
    (y : Nat) : Matches left a u v x y := by
  let l (c : Control) := if left then c.front else c.front++ticks 2 (a*x)++c.mid
  let r (c : Control) := if left then c.mid++ticks 2 (a*x)++c.last else c.last
  have j c n : plan left c n (a*x)=l c ++ rep Five.unit n ++ r c := by
    cases left <;> simp only [plan,layout,l,r,store,List.append_assoc,if_true,
      Bool.false_eq_true,if_false]
  simp only [Matches,j] at h g ⊢
  exact Twist.all h g y

theorem corners (left : Bool) (a : Nat) (u v : Control) :
    (∀ x y : Fin 2, Matches left a u v x.val y.val) ↔
    ∀ x y : Nat, Matches left a u v x y := by
  constructor
  · exact fun e x y => along (across (e 0 0) (e 1 0) x) (across (e 0 1) (e 1 1) x) y
  · exact fun e x y => e x.val y.val

def residual (left : Bool) (o : Op) (r : Digit) (c : Control) : Control :=
  ⟨below c.front (marker r o),below c.mid (middleIn left r o),below c.last (lastIn left r o)⟩

def adjusted (left : Bool) (o : Op) (v : Control) : Control :=
  ⟨v.front,midTarget left o v.mid,lastTarget left o v.last⟩

theorem deposit (left : Bool) (o : Op) (v : Control) (x y : Nat) :
    plan (!left) (adjusted left o v) y (o.scale*x)=plan (!left) v y (value o x) := by
  cases left <;> simp only [value,plan,layout,adjusted,midTarget,lastTarget,Reel.ticks_add,
    List.append_assoc,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]

def Paths (left : Bool) (o : Op) (r : Digit) (c : Control) :=
  act c.front (marker r o)=enter left r o ∧
  act c.mid (middleIn left r o)=middleOut left r o ∧
  act c.last (lastIn left r o)=close r o

def Check (left : Bool) (o : Op) (r : Digit) (c v : Control) :=
  Paths left o r c ∧
  ∀ x y : Fin 2, Matches (!left) o.scale (residual left o r c) (adjusted left o v) x.val y.val

instance (left : Bool) (o : Op) (r : Digit) (c v : Control) :
    Decidable (Check left o r c v) := by
  unfold Check Paths Matches
  infer_instance

variable {left : Bool} {o : Op} {r : Digit} {c v : Control}

theorem Paths.sends (p : Paths left o r c) (e : Legal r) (x y : Nat) :
    Sends (marker r o) (plan left c (25*x+r.val) y) (close r o)
      (plan (!left) (residual left o r c) y (o.scale*x)) := by
  have f : Sends (marker r o) c.front (enter left r o) _ := ⟨p.1,rfl⟩
  have g : Sends (middleIn left r o) c.mid (middleOut left r o) _ := ⟨p.2.1,rfl⟩
  have h : Sends (lastIn left r o) c.last (close r o) _ := ⟨p.2.2,rfl⟩
  cases left
  · exact f.join ((((load true o e y).join g).join (calculate o r x)).join h)
  · exact f.join ((((calculate o r x).join g).join (load false o e y)).join h)

theorem exact (e : Legal r) :
    Check left o r c v ↔ Paths left o r c ∧ ∀x y,
    send 0 (below (plan left c (25*x+r.val) y) (marker r o))=
      send 0 (plan (!left) v y (value o x)) := by
  unfold Check
  rw [corners]
  refine and_congr_right (fun p => ?_)
  simp only [Matches,(p.sends e _ _).2,deposit]

theorem Check.writes (g : Check left o r c v) (e : Legal r) (h x y : Nat) :
    Five.Writes h (plan left c (25*x+r.val) y) (marker r o) (close r o)
      (plan (!left) v y (value o x)) :=
  ⟨(g.1.sends e x y).1,fun s _ => Normal.same ((exact e).mp g |>.2 x y) s⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
