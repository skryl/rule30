import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanFirst

/-! The first XOR is the actual clear/invert mode of a latch.
Two more instructions use the preceding latch outputs as data,
leaving R AND NOT S on the direct emitting cell. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray)
set_option maxRecDepth 6400
set_option maxHeartbeats 1350000

structure Instruction (x : Row) (u : Nat) (m : Bool) : Prop where
  mode : Trio.bit x 400 u=m
  high : Trio.bit x 401 (u+1)=true
  wire : Trio.bit x 402 (u+1)=(!m)
  effect : Trio.bit x 403 (u+2)=applyMode m (Trio.bit x 403 (u+1))

theorem command {x : Row} {u : Nat} {m : Bool} (a : Trio.bit x 400 u=m)
    (b : Trio.bit x 401 (u+1)=true) (d : Trio.bit x 402 (u+1)=(!m)) :
    Instruction x u m := by
  refine ⟨a,b,d,?_⟩
  rw [Trio.bit] at b d
  rw [Trio.bit,Trio.bit,show u+2=u+1+1 by omega,Carrier.advance,
    show (↑(403:Nat):Int)-2=↑(401:Nat) by decide,show (↑(403:Nat):Int)-1=↑(402:Nat) by decide,b,d]
  exact (show ∀a b : Bool,localRule true (!a) b=applyMode a b by decide) _ _

private theorem seed : ∀r s : Bool,
    present 191 403 r s=(r && s) ∧
    present 191 401 r s=true ∧ present 191 402 r s=(!(s ^^ r)) ∧
    present 191 400 r s=(!s) ∧
    present 192 401 r s=true ∧ present 192 402 r s=(!(!s)) ∧
    present 192 400 r s=(!s) ∧
    present 193 401 r s=true ∧ present 193 402 r s=(!(!s)) := by decide +kernel

theorem instructions (r s c : Bool) (k : Nat) :
    Trio.bit (row r s c) 403 (visit k+2)=(r && s) ∧
    Instruction (row r s c) (visit k+1) (s ^^ r) ∧
    Instruction (row r s c) (visit k+2) (!s) ∧
    Instruction (row r s c) (visit k+3) (!s) := by
  obtain ⟨a,b,d,e,f,g,h,i,j⟩ := seed r s
  exact ⟨(small r s c k 2 _ (by decide : 403≤591)).trans a,
    command (written r s c k) ((small r s c k 2 _ (by decide)).trans b)
      ((small r s c k 2 _ (by decide)).trans d),
    command ((small r s c k 2 _ (by decide)).trans e)
      ((small r s c k 3 _ (by decide)).trans f) ((small r s c k 3 _ (by decide)).trans g),
    command ((small r s c k 3 _ (by decide)).trans h)
      ((small r s c k 4 _ (by decide)).trans i) ((small r s c k 4 _ (by decide)).trans j)⟩

theorem steps (r s c : Bool) (k : Nat) :
    Trio.bit (row r s c) 403 (visit k+3)=(s ^^ r) ∧
    Trio.bit (row r s c) 403 (visit k+4)=(!r && !s) ∧
    Trio.bit (row r s c) 403 (emit k)=(r && !s) := by
  obtain ⟨a,g,h,i⟩ := instructions r s c k
  have b : Trio.bit (row r s c) 403 (visit k+3)=applyMode (s ^^ r) (r && s) :=
    g.effect.trans (congrArg (applyMode (s ^^ r)) a)
  have v := b.trans ((show ∀r s : Bool,applyMode (s ^^ r) (r && s)=(s ^^ r) by decide) r s)
  have w : Trio.bit (row r s c) 403 (visit k+4)=(!r && !s) :=
    (h.effect.trans (congrArg (applyMode (!s)) v)).trans
      ((show ∀r s : Bool,applyMode (!s) (s ^^ r)=(!r && !s) by decide) r s)
  exact ⟨v,w,(i.effect.trans (congrArg (applyMode (!s)) w)).trans
    ((show ∀r s : Bool,applyMode (!s) (!r && !s)=(r && !s) by decide) r s)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
