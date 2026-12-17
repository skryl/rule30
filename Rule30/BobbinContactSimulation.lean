import Rule30.BobbinContactClock

/-! A common alarm and a unique scheduled parse for all four startup rows. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def Rel (n : Nat) (s : CTS.Config source) (z : Row) :=
  ∃ (a b : Bool) (i : Nat),Pin.live a b i ∧ s=Pin.state a b i ∧ z=now n a b i ∧
    ∀ j v,parse n a b i z j v ↔ i=j ∧ v=s.tape

theorem current (n : Nat) (h : Pin.live a b i) :
    Rel n (Pin.state a b i) (now n a b i) := ⟨a,b,i,h,rfl,rfl,unique n a b h⟩

theorem within (n : Nat) (h : Pin.live a b i) (q : (a && b)=false) : Pin.time a b i<arrival n := by
  have v := Crossing.within (delay n) h q
  exact Nat.lt_trans v (Nat.lt_add_of_pos_right (by decide : 0<21))

variable {c : CTS.Config source} {z : Row}

theorem final (r : Rel n c z) (q : CTS.halted c) : alarm.eventually z := by
  obtain ⟨a,b,i,h,rfl,rfl,_⟩ := r
  have e := (Pin.exact a b).mp ⟨i,q⟩
  refine ⟨arrival n-Pin.time a b i,?_⟩
  rw [now,real,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within n h e))]
  exact ((decision n a b).2.1 e).1

theorem next (r : Rel n c z) (q : ¬CTS.halted c) :
    ∃ k : Nat,0<k ∧ Rel n (CTS.next c) (run z k) ∧
      ∀ t,t<k → ¬alarm.fires (run z t) := by
  obtain ⟨a,b,i,h,rfl,rfl,_⟩ := r
  have e : Pin.live a b (i+1) := by
    intro k u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|l
    · exact q
    exact h _ l
  have f := Pin.strict e (Nat.lt_succ_self _)
  refine ⟨Pin.time a b (i+1)-Pin.time a b i,by omega,?_,?_⟩
  · rw [now,real,←run_add,Nat.add_sub_of_le (Nat.le_of_lt f)]
    have m := current n e
    rw [Pin.state,Queue.Flare.Focus.Path.successor] at m
    exact m
  intro t l
  rw [now,real,←run_add]
  cases g : a && b
  · have := within n e g
    exact prior n _ _ (by omega)
  exact (decision n a b).2.2 g _

def simulation (n : Nat) :=
  (⟨Rel n,final,next⟩ : Simulation (@CTS.next source) CTS.halted alarm)

theorem begins (n : Nat) (a b : Bool) :
    (simulation n).Rel (CTS.initial source (Pin.input a b)) ((encoding n).row [a,b]) := by
  rw [installed]
  have r := current n (a:=a) (b:=b) (i:=0) (fun _ h => by omega)
  have t : Pin.time a b 0=0 := by
    change Pin.rate*(age 0 (Pin.input a b)-age 0 (Pin.input a b))=0
    rw [Nat.sub_self,Nat.mul_zero]
  rw [now,real,t,run] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
