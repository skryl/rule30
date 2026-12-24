import Rule30.BobbinLogicReturnCyclerTwinPulseShield

/-! A bound on regenerated Reload frames. Even a match of just the
number of 3 labels on the last preparatory row forces the residual
program to shrink. The incoming compensating train is arbitrary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
open Action (act below rep)
open Energy (threes)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

namespace Capacity

def leaves : Tape → Tape → Nat
  | [],w => threes w
  | i::p,w => leaves p (Exact.sendFast i w).ones

theorem counts (p u : Tape) : leaves p u=threes (below u p) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p ih => rw [leaves,Exact.sendFast.eq,below,ih]

theorem pair (i j k l : Digit) : threes (below [i,i+1] [j,k,l])≤2 := by
  rw [←counts]
  decide +revert +kernel

theorem unit (i j k l d : Digit) : threes (below [d] [i,j,k,l])≤2 := by
  have t (r : Digit) : threes (below [r] [j,k,l])≤2 := by
    have f := pair r j k l
    rw [show [r,r+1]=[r]++[r+1] from rfl,below.product,threes.join] at f
    omega
  have shape (i d : Digit) :
      (send i [d]).ones=[] ∨ (send i [d]).ones=[i] ∨
      (send i [d]).ones=[i+1] ∨ (send i [d]).ones=[i+2] ∨
      (send i [d]).ones=[i+2,(i+2)+1] := by decide +revert +kernel
  rw [below]
  rcases shape i d with h|h|h|h|h <;> rw [h]
  · exact Nat.zero_le _
  · exact t _
  · exact t _
  · exact t _
  exact pair _ _ _ _

theorem upper (u p : Tape) (e : p.length=4) : threes (below u p)≤2*u.length := by
  induction u generalizing p with
  | nil =>
    rw [(Sends.empty p).2]
    exact Nat.le_refl _
  | cons d u ih =>
    have a : threes (below [d] p)≤2 := by
      match p with
      | [i,j,k,l] => exact unit i j k l d
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp only [List.length_cons,List.length_nil] at e <;> omega
    have h := ih (act [d] p) (by rw [Action.length,e])
    rw [show d::u=[d]++u from rfl,Action.below.product,threes.join,List.length_append]
    change _ ≤ 2*(1+u.length)
    omega

theorem train (n : Nat) (i : Digit) (p : Tape) : below (rep token n) (i::p)=[] := by
  have e : rep token n=Drift.shifts (4*n) := by
    rw [←show Reel.ticks 3 (4*n)=Drift.shifts (4*n) from Scan.tickMap 3 _,
      Reel.ticks,rep.mul]
    rfl
  rw [below,e,Drift.moved]
  exact (Sends.empty p).2

/-- This statistic sees no extra capacity from an arbitrary count train.
The bound does not assume the initial phase is armed. -/
theorem ceiling (u : Tape) (n : Nat) :
    threes (turns (frame n u) 4).ones ≤ 2*u.length := by
  let s := frame n u
  let p := [s.write,(turn s).write,(turns s 2).write,(turns s 3).write]
  change threes (below (u ++ rep token n) p) ≤ _
  rw [below.product,show below (rep token n) (act u p)=[] from train n _ _,List.append_nil]
  exact upper u p rfl

def Load (p w : Tape) (k : Nat) := act w p=p ∧ threes (below w p)=k

theorem Load.join {p u v : Tape} {m n : Nat} (f : Load p u m) (g : Load p v n) :
    Load p (u++v) (m+n) := by
  rw [Load,Action.append,below.product,f.1,g.1,threes.join,f.2,g.2]
  exact ⟨rfl,rfl⟩

theorem Load.zero (p : Tape) : Load p [] 0 := by
  rw [Load,(Sends.empty p).1,(Sends.empty p).2]
  exact ⟨rfl,rfl⟩

theorem Load.power {p u : Tape} {m : Nat} (f : Load p u m) (n : Nat) :
    Load p (rep u n) (m*n) := by
  induction n with
  | zero => exact Load.zero _
  | succ n ih => rw [Nat.mul_succ,rep.back]; exact ih.join f

theorem Track.fixed {p w : Tape} (f : Reload.Track p w p) : act w p=p := by
  induction p generalizing w with
  | nil => rfl
  | cons i p ih => rw [act,f.2.1,ih f.2.2]

theorem copyLoad (b : Bool) (d : Digit) : Load (firstFour b) (image d) 5 := by
  refine ⟨Track.fixed (images b d),?_⟩
  rw [←counts]
  decide +revert +kernel

theorem savedLoad (b : Bool) (u : Tape) :
    Load (firstFour b) (u.flatMap image) (5*u.length) := by
  induction u with
  | nil => exact Load.zero _
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (copyLoad b d).join ih

theorem inkLoad (b a : Bool) :
    Load (firstFour b) (ink a) (if !b && !a then 0 else 5) := by
  refine ⟨Track.fixed (inks b a),?_⟩
  rw [←counts]
  decide +revert +kernel

theorem pushLoad (b a : Bool) :
    Load (firstFour b) (push a) (if b=a then 6 else 5) := by
  refine ⟨Track.fixed (pushes b a),?_⟩
  rw [←counts]
  decide +revert +kernel

def cost (b : Bool) (x : Pair) (v : Tape) : Nat :=
  5*v.length + (if b then 10 else 6)*x false + (if b then 11 else 10)*x true

theorem gateLoad (b : Bool) (x : Pair) (v : Tape) :
    Load (firstFour b) (gate x v) (cost b x v) := by
  have h := ((savedLoad b v).join (((inkLoad b false).power (x false)).join
    ((inkLoad b true).power (x true)))).join
    (((pushLoad b false).power (x false)).join ((pushLoad b true).power (x true)))
  cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,if_true,if_false,Bool.true_eq_false,cost] at h ⊢
  all_goals exact ⟨h.1,h.2.trans (by omega)⟩

theorem measured {s : State} {w : Tape} {q : Digit} {c : Nat}
    (e : s=⟨q,w⟩) (g : threes w=c) : threes s.ones=c := by
  rw [e]
  exact g

theorem evaluate {n c : Nat} {b : Bool} {u : Tape} (a : armed n b) (h : Load (firstFour b) u c) :
    threes (turns (frame n u) 4).ones=c := by
  have g : Sends (firstFour b) (rep token n) [1,1,1,1] [] := by
    rw [firstFour,←show 1+phase n=headPhase b from a]
    exact (Sends.row (balance n)).thenRun (Sends.empty [1,1,1])
  have e : (1+phase n)::act (rep token n) (firstFour b)=firstFour b ++ [1] := by
    rw [g.1,show 1+phase n=headPhase b from a]
    rfl
  have r := Scale.joined h.1 e
  rw [g.2,List.append_nil,show (firstFour b).length=4 from rfl] at r
  unfold frame
  exact measured r h.2

theorem price {n : Nat} {b : Bool} (a : armed n b) (x : Pair) (v : Tape) :
    threes (turns (frame n (gate x v)) 4).ones=cost b x v :=
  evaluate a (gateLoad b x v)

/-- A deliberately weak numerical budget. No literal agreement on
phase, history, or any row is required. -/
def Covers (u : Tape) (x : Pair) (v : Tape) : Prop :=
  ∃b, cost b x v ≤ 2*u.length

variable {u v w : Tape} {m n k : Nat} {b : Bool} {x : Pair}

theorem budget {i j k l : Nat} (a : i=j) (b : i≤k) (h : k≤l) : j≤l := by
  rw [←a]
  exact Nat.le_trans b h

theorem sufficient (a : armed n b)
    (h : threes (turns (frame n (gate x v)) 4).ones ≤ threes (turns (frame m u) 4).ones) :
    Covers u x v := ⟨b, budget (price a x v) h (ceiling u m)⟩

theorem overlap (a : armed n b) (g : k≤4)
    (e : turns (frame m u) k=turns (frame n (gate x v)) k) : Covers u x v := by
  apply sufficient (m:=m) a
  rw [←Nat.add_sub_of_le g,turns.add,turns.add,e]
  exact Nat.le_refl _

theorem Covers.shrink (e : Covers u x v) :
    5*v.length + 6*x false + 10*x true ≤ 2*u.length := by
  obtain ⟨b,h⟩ := e
  cases b <;> simp only [cost,Bool.false_eq_true,if_true,if_false] at h <;> omega

/-- Concatenation of possible returns, allowing a different incoming
train, residue and spelling of the gate at each use. -/
inductive Chain : Tape → List Pair → Tape → Prop
  | nil (u) : Chain u [] u
  | cons {u x v xs w} : Covers u x v → Chain v xs w → Chain u (x::xs) w

theorem Chain.contract {xs : List Pair} (h : Chain u xs w) :
    5^xs.length * w.length ≤ 2^xs.length * u.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons u x v xs w e _ ih =>
    have l := e.shrink
    have g : 5*v.length ≤ 2*u.length := by omega
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = 5*(5^xs.length*w.length) := by rw [Nat.mul_comm _ 5,Nat.mul_assoc]
      _ ≤ 5*(2^xs.length*v.length) := Nat.mul_le_mul_left _ ih
      _ = 2^xs.length*(5*v.length) := by rw [Nat.mul_left_comm]
      _ ≤ 2^xs.length*(2*u.length) := Nat.mul_le_mul_left _ g
      _ = _ := by rw [Nat.mul_assoc]

theorem Chain.nonincrease {xs : List Pair} (h : Chain u xs w) :
    w.length≤u.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons e _ ih => have l := e.shrink; omega

theorem Chain.spent {xs : List Pair} (h : Chain u xs w) (e : u=[]) :
    w=[] ∧ ∀x∈xs, x false=0 ∧ x true=0 := by
  induction h with
  | nil => exact ⟨e,by simp⟩
  | @cons u x v xs w f _ ih =>
    have l := f.shrink
    rw [e,List.length_nil] at l
    have r := ih (List.eq_nil_of_length_eq_zero (by omega))
    refine ⟨r.1,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|t
    · omega
    exact r.2 _ t

theorem Chain.cycle {xs : List Pair} (h : Chain u (x::xs) u) :
    u=[] ∧ ∀y∈x::xs, y false=0 ∧ y true=0 := by
  have a : u=[] := by
    cases h with
    | cons g t =>
      have l := g.shrink
      have p := t.nonincrease
      exact List.eq_nil_of_length_eq_zero (by omega)
  exact h.spent a

end Capacity

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
