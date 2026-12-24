import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanSignal

/-! At every visit a live 32-to-400 transmission computes
the XOR that controls the latch three ticks later. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray)
open Rail (Contact)
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

def start (k : Nat) := 176582+16*k

def visit (k : Nat) := start k+183

def emit (k : Nat) := visit k+5

theorem short (r s c : Bool) (k v i : Nat) (l : i≤591) :
    Trio.bit (row r s c) i (start k+v)=present (6+v) i r s := by
  cases c
  · rw [Trio.bit,row,if_neg (by decide : ¬ false=true),←Carrier.add,
      show 16+(start k+v)=752+(6+v)+16*(10990+k) by unfold start;omega]
    exact readAt _ _ _ l _ _
  rw [show start k+v=752+(6+v)+16*(10989+k) by unfold start;omega]
  exact readAt _ _ _ l _ _

theorem small (r s c : Bool) (k v i : Nat) (l : i≤591) :
    Trio.bit (row r s c) i (visit k+v)=present (189+v) i r s := by
  rw [visit,Nat.add_assoc,short _ _ _ _ _ _ l,←Nat.add_assoc]

theorem evidence {x : Row} {i j u d : Nat} {q c a : Bool}
    (e : j=i+2*d+2) (v : Trio.bit x i u=q)
    (p : source x (u+d) j=(q ^^ a)) (g : ray x (u+d) (↑j-1)=false)
    (b : Trio.bit x j (u+d)=c) : Contact x i j u d q c a := by
  obtain ⟨m,h⟩ := Rail.transfer e v g b p
  refine ⟨⟨v,b,p⟩,g,m,?_,h⟩
  rw [source] at p
  rw [Trio.bit] at b ⊢
  rw [Carrier.advance,p,g,b,localRule,Bool.false_or,Bool.xor_comm]

private theorem entry : ∀r s : Bool,present 6 32 r s=r ∧ present 189 398 r s=r ∧
    present 189 399 r s=false ∧ present 189 400 r s=s := by decide +kernel

theorem flight (r s c : Bool) (k : Nat) :
    Contact (row r s c) 32 400 (start k) 183 r s false := by
  obtain ⟨p,q,g,b⟩ := entry r s
  apply evidence (by decide)
  · exact (short r s c k 0 32 (by decide)).trans p
  · rw [Bool.xor_false]
    exact (small r s c k 0 398 (by decide)).trans q
  · exact (small r s c k 0 399 (by decide)).trans g
  exact (small r s c k 0 400 (by decide)).trans b

theorem written (r s c : Bool) (k : Nat) :
    Trio.bit (row r s c) 400 (visit k+1)=(s ^^ r) := by
  have q := (flight r s c k).write
  rwa [Bool.xor_false] at q

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
