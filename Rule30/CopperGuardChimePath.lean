import Rule30.CopperGuardChimeClock

/-!
Ordinary raw queue execution and the fixed threshold station
on the very same row. The parse is a moving observation.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)

open Queue.Fast (shape)

variable (p : Program) (w : Word) (r : Nat)

def tick (j : Nat) := distance p (elapsed p w j)
def rowAt (j : Nat) := field p r (tick p w j) (origin p w r)

theorem beginning : tick p w 0=0 := by
  rw [tick,elapsed,show (state p w 0).tape=w from rfl,Nat.sub_self,distance,Nat.mul_zero]

theorem physical (j : Nat) (i : Int) :
    rowAt p w r j i=run (origin p w r) (tick p w j)
      (i+↑(tick p w j)+↑(distance p r)) := by
  rw [rowAt,field,frame,slideRun,slide]

theorem actual (j : Nat) :
    rowAt p w r j=(current p w).row (elapsed p w j) := viewAt _ _ _ _

theorem unique {j : Nat} (h : live p w j) (k : Nat) (v : Word) :
    parse (current p w) (raw p).length (rowAt p w r j) k v=true ↔
      j=k ∧ v=(state p w j).tape := by
  have e : (current p w).E=age 0 w := rfl
  obtain ⟨_,a,b⟩ := Queue.Binary.reaches e h
  rw [actual]
  exact Queue.Binary.parsed _ a b k v

theorem command {j : Nat} (h : live p w (j+1)) :
    ∃ d, 0<d ∧ (∀ n,Move (current p w) (shape p) (rowAt p w r j) n ↔ n=d) ∧
      tick p w (j+1)=tick p w j+scale p*d := by
  obtain ⟨_,_,d,u,v,a,_⟩ := Queue.Binary.move (heading p w) rfl h
  rw [actual]
  refine ⟨d,u,v,?_⟩
  rw [tick,tick,distance,distance,←a,Nat.mul_add]

theorem strictly {j k : Nat} (h : live p w k) (l : j<k) : tick p w j<tick p w k :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier (heading p w) rfl h l) (speed p)

theorem stationTest (v : Nat) :
    (∃ t,v≤t ∧ heard (origin p w r) t) ↔ r<age 0 w :=
  restart p _ _ _

end Rule30.Copper.GuardChime
