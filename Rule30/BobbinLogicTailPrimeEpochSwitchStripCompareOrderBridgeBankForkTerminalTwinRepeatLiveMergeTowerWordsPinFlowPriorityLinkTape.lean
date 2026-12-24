import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkGate

/-! Read the original Priority layout directly. Each slot's
payload becomes the origin for its own copy of the circuit.
The same physical cells participate in overlapping copies. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray)

def station (x : Row) (k : Nat) := Order.shift x (upper k-1)

def output (k : Nat) : Int := upper k+1

structure Next (w : Tape) (k d : Nat) (b c : Bool) : Prop where
  pos : 0<d
  here : w k=some b
  next : w (k+d)=some c
  clear : ∀j : Nat,k<j → j<k+d → w j=none

theorem move (x : Row) (k t : Nat) (i : Int) :
    ray (station x k) t i=ray x t (upper k-1+i) := by
  rw [station,Order.translate];rfl

variable {w : Tape} {k d : Nat} {b c : Bool}

theorem pair (h : Next w k d b c) (v : Bool) (y : Row) :
    Pair (station (prepare v w y) k) d b c := by
  have a := raw v w y k
  have f := raw v w y (k+d)
  rw [h.here] at a
  rw [h.next] at f
  unfold station Order.shift
  refine ⟨h.pos,?_,?_,?_,?_,?_⟩
  · rw [Int.add_zero];exact a.2
  · rw [show upper k-1+1=upper k by omega];exact a.1
  · rw [show upper k-1+mark d=upper (k+d) by unfold upper mark;omega];exact f.1
  · rw [show upper k-1+(mark d-1)=upper (k+d)-1 by unfold upper mark;omega];exact f.2
  intro i u l
  unfold mark at u
  rw [prepare,if_pos (by unfold upper;omega),field]
  let n := (-1-(upper k-1+i)).toNat
  have e : 8*k+2≤n ∧ n<8*(k+d) := by unfold n upper;omega
  by_cases q : n/8=k
  · rw [q,h.here]
    change (decide (n%8=0) || (decide (n%8=1) && b))=false
    rw [decide_eq_false (by omega),decide_eq_false (by omega)]
    rfl
  rw [h.clear (n/8) (by omega) (by omega)]

def slot (b a z : Bool) (i : Nat) :=
  if i≤1 then b else if i≤9 then a else z

theorem layout : ∀b a z : Bool,∀i : Fin 18,
    let n := 17-i.val
    model b a z i.val=(decide (n%8=0) || (decide (n%8=1) && slot b a z i.val)) := by
  decide +kernel

theorem install {a z : Bool} {m : Nat} (l : 1≤k) (r : m≤17)
    (f : w k=some b) (g : w (k-1)=some a) (h : 9<m → 2≤k ∧ w (k-2)=some z)
    (v : Bool) (y : Row) :
    ∀i : Int,0≤i → i≤↑m → station (prepare v w y) k i=model b a z i := by
  intro i li hi
  let n := (-1-(upper k-1+i)).toNat
  have q : n+ i.toNat =8*k+1 := by
    by_cases u : 9<m
    · have p := (h u).1;unfold n upper;omega
    unfold n upper;omega
  have s : w (n/8)=some (slot b a z i.toNat) := by
    unfold slot
    split
    · rw [show n/8=k by omega,f]
    split
    · rw [show n/8=k-1 by omega,g]
    have e := h (by omega)
    rw [show n/8=k-2 by omega,e.2]
  have a0 : upper k-1+i<0 := by
    by_cases u : 9<m
    · have p := (h u).1;unfold upper;omega
    unfold upper;omega
  have e := layout b a z ⟨i.toNat,by omega⟩
  dsimp only at e
  rw [Int.toNat_of_nonneg li] at e
  rw [station,Order.shift,prepare,if_pos a0,field,s,e,
    show n%8=(17-i.toNat)%8 by omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
