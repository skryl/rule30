import Rule30.TwoReachHigh
import Rule30.DoubleRelayGuard

/-!
For a residual class, a miss is always identity. The enabled half
of the conditional map library suffices. This removes three copies
of the class test and the marker from every slot. Any function of
the class and the actual carried high flags can be the final map.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five (Device)
open Rule30.Two.Feedback.Five
open Ray (Label Table)
open Register (Reg Map Test encode layer index)

variable {m : Nat}

def gate (g : Test) (f : Map) : Device :=
  let a := layer (index f)
  (Device.map (a 0)).seq (g.device.seq ((Device.map (a 1)).seq
    (g.device.seq ((Device.map (a 2)).seq (g.device.seq (Device.map (a 3)))))))

theorem cost (g : Test) (f : Map) : (gate g f).cost=40+3*g.device.cost := by
  simp only [gate,Device.cost_seq,Device.cost_map]
  omega

theorem response (g : Test) (f : Map) (r : Reg) :
    (gate g f).action (encode r)=encode (if g.bit then f r else r) := by
  have h := g.controls
  unfold Register.Controls at h
  simp only [gate,Device.apply_seq,Device.apply_map,h]
  exact Register.correct f g.bit r

def batch (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat) (f : Nat → Map) : Nat → Device
  | 0 => Device.skip
  | k+1 => (batch t p s i f k).seq (gate (query t p s i k) (f k))

def layerCost (t : Nat) (q : Label m) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => layerCost t q i k+(40+9*(pins t q i k).length)

theorem batch_cost (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat) (f : Nat → Map) (k : Nat) :
    (batch t p s i f k).cost=layerCost t s.pc i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batch,Device.cost_seq,ih,cost,query_cost,layerCost]
    omega

theorem batch_action (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat)
    (f : Nat → Map) (r : Reg) (k : Nat) :
    (batch t p s i f k).action (encode r)=
      encode (if aim t p s i<k then f (aim t p s i) r else r) := by
  induction k with
  | zero => rw [if_neg (by omega)];rfl
  | succ k ih =>
    rw [batch,Device.apply_seq,ih,response]
    simp only [query_iff,show tag t (Pair.atStart p s i)=aim t p s i by rfl]
    by_cases e : aim t p s i=k
    · rw [if_pos e,if_neg (by omega),if_pos (by omega),e]
    rw [if_neg e]
    by_cases h : aim t p s i<k
    · rw [if_pos h,if_pos (by omega)]
    rw [if_neg h,if_neg (by omega)]

def stage (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat) (f : Nat → Map) :=
  batch t p s i f (fields m)

theorem stage_action (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat)
    (f : Nat → Map) (r : Reg) :
    (stage t p s i f).action (encode r)=encode (f (aim t p s i) r) := by
  rw [stage,batch_action,if_pos (show aim t p s i<fields m from bound _ _)]

def lead (t : Nat) (p : Table m) (s : Ray.State m) : Nat → Device
  | 0 => Device.skip
  | i+1 => (lead t p s i).seq (stage t p s i (update t p))

def price (t : Nat) (q : Label m) : Nat → Nat
  | 0 => 0
  | i+1 => price t q i+layerCost t q i (fields m)

theorem lead_cost (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat) :
    (lead t p s i).cost=price t s.pc i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lead,Device.cost_seq,ih,stage,batch_cost,price]

theorem lead_action (t : Nat) (p : Table m) (s : Ray.State m) (i : Nat) :
    (lead t p s i).action (encode (code t s))=encode (code t (Pair.atStart p s i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [lead,Device.apply_seq,ih,stage_action,aim,result,Pair.atStart,Pair.atStart,Pair.advance]

end Rule30.Two.Reach.High.Finish
