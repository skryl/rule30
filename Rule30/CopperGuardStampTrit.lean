import Rule30.CopperGuardStampMark

/-! Every reading uses exactly the same two adjacent sites.
The observer never moves or feeds a value back to Rule 30. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

abbrev Trace := Nat → Fin 3

def sample (x : Row) (i : Int) : Fin 3 := if x i then 2 else if x (i-1) then 1 else 0

def record (r : Nat → Row) (i : Int) (t : Nat) : Trace := fun j => sample (r (t+j)) i

def cell (s : Trace) : Nat → Nat → Bool
  | 0,u => decide (s u=2)
  | 1,u => if s u=2 then decide (s (u+1)≠2) else decide (s u=1)
  | d+2,u => cell s (d+1) (u+1) ^^ (cell s (d+1) u || cell s d u)

def Flow (r : Nat → Row) (i : Int) := ∀t j, j≤i → r (t+1) j=step (r t) j

variable {r : Nat → Row} {i : Int} {s z : Trace} {d m t u : Nat}

theorem orbit (x : Row) (i : Int) : Flow (run x) i := fun _ _ _ => rfl

private theorem second (x y : Row) (i : Int) (h : y i=step x i) :
    (if sample x i=2 then decide (sample y i≠2) else decide (sample x i=1))=x (i-1) := by
  cases p : x i <;> cases q : x (i-1) <;> cases w : y (i-1) <;>
    simp [sample,h,step,localRule,p,q,w]

theorem decode (h : Flow r i) (d u : Nat) :
    cell (record r i t) d u=r (t+u) (i-↑d) := by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    match d with
    | 0 =>
      cases p : r (t+u) i <;> cases q : r (t+u) (i-1) <;>
        simp [cell,record,sample,p,q]
    | 1 =>
      rw [cell,Int.natCast_one]
      simp only [record,←Nat.add_assoc]
      exact second _ _ _ (h _ _ (by omega))
    | d+2 =>
      rw [cell,ih _ (by omega),ih _ (by omega),ih _ (by omega),←Nat.add_assoc,
        h _ _ (by omega),step,localRule,
        show i-↑(d+1:Nat)-1=i-↑(d+2:Nat) by omega,show i-↑(d+1:Nat)+1=i-↑d by omega]
      simp

def Same (s z : Trace) (m : Nat) := ∀u≤m,s u=z u

theorem copy (e : Same s z m) (b : d+u≤m) : cell s d u=cell z d u := by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    match d with
    | 0 => rw [cell,cell,e _ (by omega)]
    | 1 => rw [cell,cell,e _ (by omega),e _ (by omega)]
    | d+2 => rw [cell,cell,ih _ (by omega) (by omega),ih _ (by omega) (by omega),
        ih _ (by omega) (by omega)]

end Rule30.Copper.GuardStamp
