import Rule30.CouplerStripeSelectBankLatchDetect
import Rule30.CouplerStripeSelectBankLatchMachine

/-! One previously unknown gate output changes the
local instruction at every generated rank. Both settings of the
receiving operand recur and both come from a previous emission. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Gate (Op)
open Rule30.WriteChain.Bank.Degree (Word)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap installed)
open Dispatch (build atLoad)
open Cascade (index settledAt)
attribute [local irreducible] Carrier.ray index Dispatch.build Dispatch.atLoad Dispatch.emits

def early (xs : List Op) (n : Nat) (v : Word) :=
  Dispatch.emits xs n v 0 n

def Input (xs : List Op) (n : Nat) (v : Word) (m u : Nat)
    (z : Bool) (a : Bool × Bool) :=
  let x := build xs n v z
  let s := atLoad xs n
  let j := index x s m
  let p := interval m
  let t := s+u
  early xs n v+j+3<t ∧ action x j t=a ∧
  ∀r k,∃i,(i=k ∨ i=k+1) ∧
    Relay.Fire x (tap n) (early xs n v+p*i) (Gate.follow xs z) ∧
    Previous x j p (t+p*i) r ∧ Frame x j p (t+p*i) r a

variable {xs : List Op} {n m u bound : Nat} {v : Word} {z : Bool}

theorem input (b : n<m) (l : Response.firstDate xs n v m bound+interval m≤u) :
    Input xs n v m u z (act (build xs n v z) (atLoad xs n) m u) := by
  let x := build xs n v z
  let s := atLoad xs n
  let j := index x s m
  let p := interval m
  have g := Response.live (Dispatch.initial xs n v z) m
  have y : due x s m≤s+u ∧ early xs n v+j+3<s+u := by
    unfold Response.firstDate Response.ready at l
    dsimp only at l
    unfold due early j x s
    cases z <;> omega
  obtain ⟨d,a⟩ := y
  unfold due at d
  have e : settledAt x s m≤s+u := by omega
  refine ⟨a,rfl,fun r k => ?_⟩
  obtain ⟨i,c,f⟩ := independent g e k r
  refine ⟨i,c,Response.send _ _ _ _ _ b _ (Nat.dvd_mul_right _ _),?_,f⟩
  rw [←f.initial]
  exact previous g (by change settledAt x s m+interval m≤s+u+p*i;omega)

theorem varied (xs : List Op) (n : Nat) (v : Word) (m bound : Nat)
    (b : n<m) (d : Gate.follow xs false≠Gate.follow xs true) :
    ∃u a c,bound≤u ∧ u<Response.firstDate xs n v m bound+interval m+interval m ∧
      a≠c ∧ Input xs n v m u false a ∧ Input xs n v m u true c := by
  have e := Dispatch.initial xs n v
  have l : Response.ready (build xs n v false) (build xs n v true)
      (atLoad xs n) (atLoad xs n) m≤Response.firstDate xs n v m bound+interval m :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
  obtain ⟨u,f,g,a⟩ := separates (e false) (e true) b l
    (fun z => d (Bool.xor_left_inj.mp z.1))
  refine ⟨u,_,_,?_,g,a,input b f,input b f⟩
  unfold Response.firstDate at f
  dsimp only at f
  omega

end Rule30.WriteChain.Select.Bank.Latch
