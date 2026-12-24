import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLink

/-! A record remembers its own payload indefinitely in
the absence of a successor. Otherwise its first falling
marker announces the new payload. The stored complement
and that arrival are compared on the next tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray)

variable {x : Row} {d t : Nat} {b c : Bool}

theorem base (x : Row) (t : Nat) :
    ray (clean x) t 0=x 0 := by
  induction t with
  | zero => simp [ray,Rule30.run,clean]
  | succ t ih =>
    rw [Carrier.advance,clear _ _ _ (by decide),clear _ _ _ (by decide),ih]
    simp [localRule]

theorem on (h : x 1=true) (t : Nat) : ray (clean x) t 1=true := by
  induction t with
  | zero => simp [ray,Rule30.run,clean,h]
  | succ t ih =>
    rw [Carrier.advance,clear _ _ _ (by decide),ih]
    simp [localRule]

theorem memory (h : x 1=true) (l : 0<t) : ray (clean x) t 2=(!x 0) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [Carrier.advance,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
      base,on h]
    simp [localRule]

theorem known (p : Pair x d b c) (l : t<4*d) :
    ray x t 0=b ∧ ray x t 1=true := by
  rw [prior p l 0 (by decide),prior p l 1 (by decide),base,p.here,on p.ready]
  exact ⟨rfl,rfl⟩

theorem arrived (p : Pair x d b c) :
    ray x (4*d) 0=c ∧ ray x (4*d) 1=false ∧ ray x (4*d) 2=(!b) := by
  have f := p.pos
  have w := bit p (2*d) (by omega)
  rw [show 2*(2*d)=4*d by omega,show edge d (4*d)-1=0 by unfold edge mark;omega] at w
  refine ⟨w,?_,?_⟩
  · have g := marker p (t:=4*d-1) (by omega)
    rw [show edge d (4*d-1)= -1 by unfold edge mark;omega] at g
    have z := (known p (t:=4*d-1) (by omega)).2
    rw [show 4*d=4*d-1+1 by omega,Carrier.advance,show (1:Int)-2= -1 by decide,g,z]
    simp [localRule]
  rw [later p _ (by decide),memory p.ready (by omega),p.here]

theorem equal (p : Pair x d b c) : ray x (4*d+1) 2=(b == c) := by
  obtain ⟨v,h,a⟩ := arrived p
  rw [Carrier.advance,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,v,h,a]
  cases b <;> cases c <;> decide

theorem quiet (h : x 1=true) (g : ∀i : Int,i<0 → x i=false) (t : Nat) :
    ray x t 0=x 0 ∧ ray x t 1=true ∧ ray x (t+1) 2=(!x 0) := by
  have f : clean x=x := by
    funext i
    unfold clean
    split
    · exact (g i (by assumption)).symm
    rfl
  exact ⟨f ▸ base x t,f ▸ on h t,f ▸ memory h (Nat.succ_pos t)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
