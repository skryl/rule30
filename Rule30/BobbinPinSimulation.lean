import Rule30.BobbinPinWindows

/-! Every five-rule command has the unique binary parse on the same stationary-alarm orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def state (a b : Bool) := Queue.Flare.Focus.Path.state source (input a b)
def now (a b : Bool) (i : Nat) := run (row a b) (time a b i)
def parse (a b : Bool) (i : Nat) (z : Row) (j : Nat) (v : Word) :=
  Queue.Binary.parse (clock a b) (Queue.Fast.raw source).length (view z (time a b i)) j v=true

def Rel (s : CTS.Config source) (z : Row) :=
  ∃ (a b : Bool) (i : Nat),live a b i ∧ s=state a b i ∧ z=now a b i ∧
    ∀ j v,parse a b i z j v ↔ i=j ∧ v=s.tape

theorem current (h : live a b i) : Rel (state a b i) (now a b i) :=
  ⟨a,b,i,h,rfl,rfl,unique a b h⟩

theorem strict (h : live a b j) (l : i<j) : time a b i<time a b j :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (loaded a b) rfl h l) (by decide : 0<rate)

theorem within (h : live a b i) (q : (a && b)=false) : time a b i<due := by
  obtain ⟨u,d⟩ := ending q
  rcases Nat.lt_trichotomy i (stop a b) with l|l|l
  · exact Nat.lt_trans (strict u l) d
  · rw [l];exact d
  exact False.elim (h _ l ((exhaustion q _).mpr (Nat.le_refl _)))

variable {s : CTS.Config source} {z : Row}

theorem final (r : Rel s z) (q : CTS.halted s) : Watched.alarm.eventually z := by
  obtain ⟨a,b,i,h,rfl,rfl,_⟩ := r
  have e := (exact a b).mp ⟨i,q⟩
  refine ⟨due-time a b i,?_⟩
  rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt (within h e))]
  exact ((ordinary a b).1 e).1

theorem next (r : Rel s z) (q : ¬CTS.halted s) :
    ∃ k : Nat,0<k ∧ Rel (CTS.next s) (run z k) ∧
      ∀ t,t<k → ¬Watched.alarm.fires (run z t) := by
  obtain ⟨a,b,i,h,rfl,rfl,_⟩ := r
  have e : live a b (i+1) := by
    intro k u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|l
    · exact q
    exact h _ l
  have f := strict e (Nat.lt_succ_self _)
  refine ⟨time a b (i+1)-time a b i,by omega,?_,?_⟩
  · rw [now,←run_add,Nat.add_sub_of_le (Nat.le_of_lt f)]
    have m := current e
    rw [state,Queue.Flare.Focus.Path.successor] at m
    exact m
  intro t l
  rw [now,←run_add]
  cases g : a && b
  · have := within e g
    exact ((ordinary a b).1 g).2 _ (by omega)
  exact (ordinary a b).2 g _

def simulation := (⟨Rel,final,next⟩ : Simulation (@CTS.next source) CTS.halted Watched.alarm)

theorem begins (a b : Bool) :
    simulation.Rel (CTS.initial source (input a b)) (encoding.row [a,b]) := by
  rw [installed]
  have r := current (a:=a) (b:=b) (i:=0) (fun _ h => by omega)
  have t : time a b 0=0 := by
    change rate*(age 0 (input a b)-age 0 (input a b))=0
    rw [Nat.sub_self,Nat.mul_zero]
  rw [now,t,run] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
