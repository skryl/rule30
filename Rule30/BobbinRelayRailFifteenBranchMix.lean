import Rule30.BobbinRelayRailFifteenBranchProgram
import Rule30.BobbinRelayRailFifteenProgram

/-!
A shared instruction stream. Ordinary arithmetic uses exactly the
pairs of records of the period-15 machine. The two destructive
tests, raw NOR and five-state programs return in its native format.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
open RingScan Carry Shadow.Control Counter Counter.Dispatch.Recount
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def three := pulse15++(pulse15++pulse15)
def pairStock (a b : Bool) (s : Tape) :=
  Rec.concat (record a) 237 (Rec.concat (record b) 237 (fillTrace three s))

theorem arithmetic {x s : Tape} {n i : Nat} {a b : Bool} (h : Loaded x n i (pairStock a b s))
    (ok : 0<i+a.toNat+b.toNat) :
    Loaded (passes x 45) (n+474) (i+a.toNat+b.toNat-1) s := by
  have w : Window x n 237 (record a) := fun j hj => (congrFun h.tail j).trans (if_pos hj)
  have t : drop x (n+237)=Rec.concat (record b) 237 (fillTrace three s) := by
    rw [Rec.split,h.tail,pairStock,Rec.tail]
  have v : Window x (n+237) 237 (record b) := fun j hj => (congrFun t j).trans (if_pos hj)
  have r := add (add h.value w) v
  rw [weight_eq,weight_eq,show i+(1+a.toNat)+(1+b.toNat)=i+a.toNat+b.toNat-1+3 by omega] at r
  have c : At x (n+474) (three++train (i+a.toNat+b.toNat-1)) := r
  obtain ⟨p,g⟩ := c.take
  exact ⟨g,restore three p (by rw [show n+474=n+237+237 by omega,Rec.split,t,Rec.tail])⟩

inductive Order where
  | arithmetic (a b : Bool)
  | normalize
  | simple (b : Bool)
  | feedback (b : Bool)
  | rail (w : Rail.Word)
  deriving Repr, DecidableEq

namespace Order

def code : Order → Pipe
  | .arithmetic a b => .head (record a) 237 (.head (record b) 237 (.delay three .endP))
  | .normalize => .head plate.testBit 118 (.delay lead .endP)
  | .simple b => .head (switchWord b).testBit 49 Dispatch.landing
  | .feedback b => .head Dispatch.plate 16 (.delay (trits Dispatch.terminal)
      (.head (mask b) 36 (.delay (trits boundary) Dispatch.tailCode)))
  | .rail w => Dispatch.program w

def result (i : Nat) : Order → Nat
  | .arithmetic a b => i+a.toNat+b.toNat-1
  | .normalize => Branch.normalize i
  | .simple b | .feedback b => (nor i b).toNat
  | .rail w => (Dispatch.result w (i == 0)).toNat

def legal (i : Nat) : Order → Prop
  | .arithmetic a b => 0<i+a.toNat+b.toNat
  | _ => True

theorem cost (o : Order) : 118≤o.code.width ∧ 4≤o.code.depth := by
  cases o with
  | rail w =>
    rw [code,(Dispatch.cost w).1,(Dispatch.cost w).2]
    omega
  | _ => decide +revert

theorem fit (o : Order) (i : Nat) : o.result i≤i+1 := by
  cases o with
  | arithmetic a b => cases a <;> cases b <;> simp [result] <;> omega
  | _ => first | exact Nat.le_trans (Bool.toNat_le _) (by omega)
               | simp [result,Branch.normalize,Bool.toNat];split <;> omega

theorem run {x s : Tape} {n i : Nat} (o : Order) (h : Loaded x n i (o.code.encode s))
    (ok : o.legal i) : Loaded (passes x o.code.depth) (n+o.code.width) (o.result i) s := by
  cases o with
  | arithmetic a b => exact Mixed.arithmetic (a:=a) (b:=b) h ok
  | normalize =>
    have w : Window x n 118 plate.testBit := fun j hj => (congrFun h.tail j).trans (if_pos hj)
    obtain ⟨a,p⟩ := (Branch.test h.value w).take
    have t : drop x (n+118)=fillTrace lead s := by rw [Rec.split,h.tail];exact Rec.tail _ _ _
    exact ⟨p,restore lead a t⟩
  | simple b => exact Branch.execute (b:=b) h
  | feedback b => exact Dispatch.execute (b:=b) h
  | rail w => exact Dispatch.runWord (w:=w) h

end Order
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Mixed
