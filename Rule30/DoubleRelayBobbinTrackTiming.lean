import Rule30.DoubleRelayBobbinTrackSim

/-! Exact costs in individual cyclic-tag commands. Even the unused branch
at phase four enters the intermediate generation, so count all highs in
the word immediately preceding the final odd-index selection. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false

def ones (w : Word) : Nat := (w.filter id).length

theorem route (P : Word) (p b : Bool) (h : 0<P.length) :
    (Weave.middle ((machine P).route p b)).length=
      12 + if p && b then 8*(P.length-1) else 0 := by
  cases p <;> cases b <;> try rfl
  rw [Weave.cost_middle]
  simp [Weave.Machine.route,machine,emit,Function.comp_def]
  omega

theorem sweep_cost (P w : Word) (p : Bool) (h : 0<P.length) :
    Weave.cost (machine P).compile (p,w) =
      20*w.length + if p then 8*(P.length-1)*ones w else 0 := by
  induction w with
  | nil => simp [Weave.cost,Weave.stream,Weave.middle,ones]
  | cons b w ih =>
    change 8*w.length+(Weave.middle (w.flatMap ((machine P).route p))).length=_ at ih
    change 8*(b::w).length+(Weave.middle ((b::w).flatMap ((machine P).route p))).length=_
    rw [List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append,
      ←Weave.middle,←Weave.middle,route _ _ _ h]
    cases p <;> cases b <;> simp only [ones,List.filter_cons,id_eq,if_true,
      Bool.false_eq_true,if_false,List.length_cons,Bool.true_and,Bool.false_and,
      Nat.mul_succ] at ih ⊢ <;> omega

theorem clock_succ (m : Machine) (s : State) (k : Nat) :
    Weave.clock m.compile s (k+1)=
    Weave.cost m.compile s+Weave.clock m.compile (m.turn s) k := by
  induction k with
  | zero => simp [Weave.clock,Weave.state]
  | succ k ih =>
    rw [Weave.clock,ih,Weave.clock,Nat.add_assoc,m.simulated,m.simulated,
      Nat.add_comm k 1,m.advance]
    rfl

def base : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => 20*n+base k ((n+1)/2)

def commands (P w : Word) (h : Nat) :=
  base (h+2) w.length + 8*(P.length-1)*ones (pick (2^(h+1)) 0 w)

theorem thin_pick (w : Word) : pick 2 0 w=thin w := by
  apply List.ext_getElem?
  intro i
  rw [pick_at_of_pos (by decide),Nat.add_zero,thin_at]

theorem double_pick (w : Word) (m : Nat) (h : 0<m) :
    pick (2*m) 0 w=pick m 0 (thin w) := by
  apply List.ext_getElem?
  intro i
  rw [pick_at_of_pos (Nat.mul_pos (by decide) h),pick_at_of_pos h,
    Nat.add_zero,Nat.add_zero,thin_at,Nat.mul_assoc]

theorem exact_clock (P w : Word) (h t : Nat) (hP : 0<P.length)
    (e : w.length=2^h*(4*t+1)) :
    Weave.clock (machine P).compile (false,w) (h+2)=commands P w h := by
  induction h generalizing w with
  | zero =>
    rw [clock_succ,sweep_cost _ _ _ hP,halve,show w.length%2=1 by simp at e; omega,
      clock_succ,sweep_cost _ _ _ hP,Weave.clock,commands,base,base,base,thin_length]
    simp [thin_pick,Nat.add_assoc]
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^h),Nat.mul_assoc] at e
    have d : (thin w).length=2^h*(4*t+1) := by rw [thin_length,e];omega
    rw [Nat.succ_add,clock_succ,sweep_cost _ _ _ hP,halve,
      show w.length%2=0 by rw [e];omega,show decide (0=1)=false by decide,
      ih _ d,commands,commands,Nat.succ_add,base,thin_length,
      Nat.pow_succ 2 (h+1),Nat.mul_comm (2^(h+1)),double_pick _ _ (Nat.two_pow_pos _)]
    simp [base,Nat.add_assoc]

theorem reached (P w : Word) (h : Nat) (hP : 0<P.length)
    (l : w.length%2^(h+2)=2^h) :
    iterateSource CTS.next (Weave.start (machine P).compile (false,w)) (commands P w h)=
      Weave.start (machine P).compile (false,Select P w h) := by
  have e : w.length=2^h*(4*(w.length/2^(h+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l,Nat.div_add_mod]
  rw [←exact_clock _ _ _ _ hP e,Machine.reached,selected P w h l]

end Rule30.DoubleRelay.Bobbin.Track.Timing
