import Rule30.ForwardLoomBobbinNeutralBound
import Rule30.BobbinLogicReturnRebaseProgram

/-! Exact sweep dates for the valuation program, including its final
state and the live cursor sampled after each transition begins. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
open Calls.Tail.Resonance.Quotient (site entry link runtime endStep finalCost)
open Calls.Tail.Mirror.Latch (state)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

def live (d : Nat) (s : Mode) (n : Nat) := turn (entry 0 (compile d s) n)

theorem signal (d : Nat) (s : Mode) (n : Nat) :
    (live (d+1) s n).write=4+phase n := by
  have a (f : Bool → Tape) : (send 4 (Subst.Ramp.block f)).write=4 := by
    have r := (Subst.Ramp.fire (b:=false) (k:=0) (by rfl) f).1
    exact (List.cons.inj (show (send 4 (Subst.Ramp.block f)).write::_=4::_ from r)).1
  have b : (send 4 Calls.Tail.Resonance.Quotient.front).write=4 := by
    have r := (Calls.Tail.Resonance.Quotient.enter false).1
    exact (List.cons.inj (show (send 4 Calls.Tail.Resonance.Quotient.front).write::_=4::_ from r)).1
  have c (m : Nat) : (Action.rep Calls.Tail.Resonance.Quotient.unit m).count 3=m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Action.rep.back,List.count_append,ih]
      rfl
  have j (p : Digit) (u v : Tape) :
      (send p (u++v)).write=(send (send p u).write v).write := by rw [send.append];rfl
  rewrite [live,compile,entry,site]
  change (send 0 ((_ ++ (_ ++ _)) ++ _)).write=_
  rewrite [j,j,state]
  rw [j,a,b,Gear.Neutral.drift,c]

theorem leap (d : Nat) (s : Mode) (n : Nat) (b : Bool) (m : Fin 6) (t : Mode)
    (h : arms (compile d) s b=link m 0 0 (compile d t) b) :
    turns (live (d+1) s (Calls.Tail.Resonance.Quotient.count n b)) (runtime b m)=
      live d t (scalar m*n) := by
  have g := Calls.Tail.Resonance.Quotient.tick n b 0 0 (arms (compile d) s)
    m 0 (compile d t) h
  rw [Nat.zero_add] at g
  unfold live
  rw [compile]
  change turns (turns _ 1) _=_
  rw [←turns.add,Nat.add_comm]
  exact g

theorem scaleTime (d k n : Nat) :
    turns (live (d+k) .scale (5^k*n)) (75*k) = live d .scale (6^k*n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have a := leap (d+k) .scale (5^k*n) false 5 .scale rfl
    change turns (live (d+k+1) .scale (5*(5^k*n))) 75=live (d+k) .scale (6*(5^k*n)) at a
    rw [Nat.add_succ,show 5^(k+1)*n=5*(5^k*n) by rw [Nat.pow_succ];ac_rfl,
      Nat.mul_succ,Nat.add_comm (75*k),turns.add,a,
      show 6*(5^k*n)=5^k*(6*n) by ac_rfl,ih,Nat.pow_succ,Nat.mul_assoc]

theorem stripTime (d t z : Nat) (b : Bool) :
    turns (live (d+t+1) (.strip b) (size t z)) (49*t+75)=answer (b==even t) := by
  induction t generalizing b with
  | zero =>
    have a := endStep z true 0 (arms (compile d) (.strip b)) (answer b) rfl
    rewrite [show 49*0+75=75 by decide,show (b==even 0)=b by cases b <;> rfl,
      Nat.add_zero,show size 0 z=Calls.Tail.Resonance.Quotient.count z true by
        rw [size,Nat.pow_zero,Nat.one_mul];rfl,live,compile]
    have step (s : State) : turns (turn s) 75=turns s (finalCost true) :=
      (turns.add s 1 75).symm
    rewrite [step]
    exact a
  | succ t ih =>
    have a := leap (d+t+1) (.strip b) (size t z) false 0 (.strip (!b)) rfl
    rw [show scalar 0=1 by rfl,Nat.one_mul] at a
    change turns (live (d+t+1+1) (.strip b) (5*size t z)) 49=
      live (d+t+1) (.strip (!b)) (size t z) at a
    rw [Nat.add_succ d t,show size (t+1) z=5*size t z by unfold size;rw [Nat.pow_succ];ac_rfl,
      show 49*(t+1)+75=49+(49*t+75) by omega,turns.add,a,ih,
      show ((!b)==even t)=(b==even (t+1)) by rw [even];cases b <;> cases even t <;> rfl]

def time (k t : Nat) := 75*k+48+49*t+76

theorem completed {d : Nat} (t z : Nat) (h : size t z+t+2≤d) :
    let x := input d (5^(size t z))
    read x (stamp x (time (size t z) t))=answer (even t) := by
  dsimp only
  let k := size t z
  let e := d-(k+t+2)
  obtain ⟨v,m⟩ := Calls.Valuation.first t (5*z+1)
  let n := size t (z+v)
  have q : 6^k=5*n+1 := by
    rw [show 6^k=_ from m,show 5*z+1+5*v=5*(z+v)+1 by omega,Nat.add_comm]
    rfl
  have a := leap (e+t+1) .scale n true 0 (.strip true) rfl
  rw [show scalar 0=1 by rfl,Nat.one_mul] at a
  change turns (live (e+t+1+1) .scale (5*n+1)) 48=live (e+t+1) (.strip true) n at a
  rw [Fifo.exact,input,Reader.tape,Energy.install,
    show time (size t z) t=1+(75*k+(48+(49*t+75))) by unfold time k;omega,turns.add]
  change turns (live d .scale (5^k)) _=_
  rw [show d=e+t+1+1+k by unfold e k;omega,←Nat.mul_one (5^k),
    turns.add,scaleTime,Nat.mul_one,q,turns.add,a,stripTime]
  simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
