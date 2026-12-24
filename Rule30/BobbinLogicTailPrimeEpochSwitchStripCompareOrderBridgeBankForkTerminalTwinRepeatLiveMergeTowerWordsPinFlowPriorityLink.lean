import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityDegree

/-! Every occupied slot is itself an autonomous receiver
for the next occupied slot. Normalize the current payload to
ray zero and place the next record d slots to its west. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray Agree)

def mark (d : Nat) : Int := 1-8*↑d

def edge (d t : Nat) := mark d+2*↑t

def clean (x : Row) : Row := fun i => if i<0 then false else x i

structure Pair (x : Row) (d : Nat) (b c : Bool) : Prop where
  pos : 0<d
  here : x 0=b
  ready : x 1=true
  next : x (mark d)=true
  data : x (mark d-1)=c
  clear : ∀i : Int,mark d<i → i<0 → x i=false

variable {x : Row} {d t : Nat} {b c : Bool}

theorem clear (x : Row) (t : Nat) (i : Int) (l : i<0) : ray (clean x) t i=false := by
  induction t generalizing i with
  | zero => simp [ray,Rule30.run,clean,l]
  | succ t ih =>
    rw [Carrier.advance,ih _ (by omega),ih _ (by omega),ih _ l]
    rfl

theorem ahead (p : Pair x d b c) (i : Int) (l : mark d<i) : x i=clean x i := by
  rw [clean]
  split
  · exact p.clear i l (by assumption)
  rfl

theorem marker (p : Pair x d b c) (l : t<4*d) : ray x t (edge d t)=true := by
  have h : x (mark d)=(clean x (mark d) ^^ true) := by
    have h := p.pos
    rw [p.next,clean,if_pos (by unfold mark;omega),Bool.false_xor]
  rw [edge,carry (ahead p) h,clear _ _ _ (by unfold mark;omega),Bool.false_xor]

theorem bitStep (p : Pair x d b c) (l : t<4*d) :
    ray x (t+1) (edge d (t+1)-1)=(!ray x t (edge d t-1)) := by
  rw [Carrier.advance,show edge d (t+1)-1-2=edge d t-1 by unfold edge;omega,
    show edge d (t+1)-1-1=edge d t by unfold edge;omega,marker p l]
  simp [localRule]

theorem bit (p : Pair x d b c) (i : Nat) (l : 2*i≤4*d) :
    ray x (2*i) (edge d (2*i)-1)=c := by
  induction i with
  | zero => simpa [ray,Rule30.run,edge] using p.data
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega,bitStep p (by omega),bitStep p (by omega),
      Bool.not_not,ih (by omega)]

theorem prior (p : Pair x d b c) (l : t<4*d) (i : Int) (h : 0≤i) :
    ray x t i=ray (clean x) t i :=
  Pin.ahead (ahead p) t i (by unfold mark;omega)

theorem later (p : Pair x d b c) (i : Int) (h : 2≤i) :
    ray x (4*d) i=ray (clean x) (4*d) i :=
  Pin.ahead (ahead p) _ _ (by unfold mark;omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
