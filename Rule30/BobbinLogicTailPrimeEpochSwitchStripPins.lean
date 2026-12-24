import Rule30.BobbinLogicTailPrimeEpochSwitchStripWindow
import Rule30.BobbinLogicTailPrimeEpochSwitchStripConnected

/-! Two independent initial bits survive an unbounded count and
compute a NAND and a comparison. The next motion depends on both.
All other payload bits can vary independently. -/
namespace Rule30.WriteChain.Strip.Launch.Pins

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def guard (q : Bool) (v : Word) : Word :=
  q::true::false::false::false::true::false::false::false::false::false::false::
    true::false::true::false::false::false::false::false::false::false::false::false::v

def install (k : Nat) (b q : Bool) (v : Word) :=
  input (2*k+2) b (guard q v)

def count (k : Nat) := 3*(2*k+2)+1

def state (b q : Bool) (v : Word) := receiver b (guard q v)

def core (b q : Bool) := (body b (state b q []) 7).take 12

def output (b q : Bool) : Word :=
  [false,true,false,q && !b,true,q,(!q || b),!(q && b),q == b]

private theorem same {n : Nat} {v w : Word} {u : Bool}
    (h : v.take (n+1)=w.take (n+1)) :
    (raw u v).take n=(raw u w).take n := by
  rw [←raw_take,h,raw_take]

theorem guarded (b q : Bool) (v : Word) :
    (state b q v).take 12=(state b q []).take 12 := by
  rw [state,state,receiver,receiver,List.take_drop,List.take_drop]
  apply congrArg (List.drop 10)
  unfold east4 east3 east2 east1
  apply same
  apply same
  apply same
  apply same
  rfl

private theorem loop : ∀b q : Bool,
    (body b (core b q) 2).take 12=core b q := by decide +kernel

theorem stable (b q : Bool) (v : Word) (n : Nat) :
    (body b (state b q v) (2*n+7)).take 12=core b q := by
  induction n with
  | zero => exact body_take b 7 (guarded b q v)
  | succ n ih =>
    rw [show 2*(n+1)+7=2*n+7+2 by omega,body_add]
    have p := congrArg (List.take 12) ih
    simp only [List.take_take,Nat.min_self] at p
    exact (body_take b 2 (show (body b (state b q v) (2*n+7)).take 12=(core b q).take 12
      from p)).trans (loop b q)

private theorem transfer : ∀b q : Bool,
    (forward (stock 0 b (core b q)) 9).take 9=output b q := by decide +kernel

theorem table (k : Nat) (b q : Bool) (v : Word) :
    (forward (stock 0 b (body b (state b q v) (count k))) 9).take 9=output b q := by
  have h : (stock 0 b (body b (state b q v) (count k))).take (9+9)=
      stock 0 b (core b q) := by
    have p := stable b q v (3*k)
    rw [show count k=2*(3*k)+7 by unfold count;omega]
    change false::false::true::true::false::b::(body b (state b q v) (2*(3*k)+7)).take 12=_
    rw [p]
    rfl
  rw [←forward_take,h,transfer]

end Rule30.WriteChain.Strip.Launch.Pins
