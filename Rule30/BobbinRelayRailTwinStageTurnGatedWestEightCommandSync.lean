import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommand

/-!
The outward output sequence 010 resolves inverse ambiguity after one more step.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def undo (a b z : Bool) := z ^^ (a || b)

theorem westBit (x : Row) (i : Int) :
    x (i-1)=undo (x i) (x (i+1)) (Rule30.step x i) := by
  rw [undo,Rule30.step,localRule]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> decide

theorem syncBit (a b : Bool) :
    let c := undo a b false
    let d := undo c a true
    undo d c false=true := by
  cases a <;> cases b <;> decide

theorem force (x : Row) (i : Int) (p : Rule30.step x i=false)
    (q : Rule30.step x (i-1)=true) (r : Rule30.step x (i-2)=false) :
    x (i-3)=true ∧ x (i-4)= !(Rule30.step x (i-3)) := by
  have v : x (i-3)=true := by
    rw [show i-3=i-2-1 by omega,westBit x (i-2),r,
      show i-2+1=i-1 by omega,show i-2=i-1-1 by omega,westBit x (i-1),q,
      show i-1+1=i by omega,westBit x i,p]
    exact syncBit _ _
  refine ⟨v,?_⟩
  rw [show i-4=i-3-1 by omega,westBit x (i-3),v,undo]
  cases Rule30.step x (i-3) <;> simp

theorem spreadWest {x y : Row} {a k : Int}
    (h : Same (Rule30.step x) (Rule30.step y) a) (l : k≤a)
    (b : x k=y k) (c : x (k+1)=y (k+1)) : Same x y k := by
  have z (n : Nat) : x (k-↑n)=y (k-↑n) ∧ x (k-↑n+1)=y (k-↑n+1) := by
    induction n with
    | zero => simpa using And.intro b c
    | succ n ih =>
      rw [show k-↑(n+1:Nat)+1=k-↑n by omega,show k-↑(n+1:Nat)=k-↑n-1 by omega,
        westBit x (k-↑n),westBit y (k-↑n),ih.1,ih.2,h _ (by omega)]
      exact ⟨rfl,rfl⟩
  intro i t
  rw [show i=k-↑(k-i).toNat by omega]
  exact (z _).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
